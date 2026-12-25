import VastitasOracle.FlowCertificate
import VastitasOracle.FiniteLookupOrigin
import VastitasOracle.FlowRefinement
import VastitasOracle.TableLoad

set_option autoImplicit false

/-! The physical sources behind a published program. The manifests, indexed
declarations, packages, primitives, finite declarations and finite lookups of
the source files belong to the revision and to the bytes of one certificate. -/
namespace VastitasOracle.FlowCertificate
open VastitasKernel VastitasKernel.LLVM

/-- The manifest of each package in this published module occurs in the
physical files bound to the stage certificate, with the same nominal owner. -/
theorem published_manifest_metadata {s : Subject} (valid : Valid s) {requireMain : Bool}
    (p : Publication s requireMain) (disk : p.req.input.root ≠ flatPackageId.source)
    {pkg : VastitasKernel.ResourceSource.Package} (member : pkg ∈ p.req.input.packages) :
    ∃ (i : Nat) (file : PhysicalSources.File), s.sources.files[i]? = some file ∧
      file.path = pkg.id.source.toUTF8 ∧
      ManifestMetadata.read? file.text = some ⟨pkg.id.name, pkg.id.version, currentEdition⟩ := by
  obtain ⟨layout, i, file, physical, atIndex, path, fields⟩ :=
    ResourceSource.physical_manifest_metadata p.req disk member
  have same := Except.ok.inj (physical.symm.trans valid.physical)
  exact ⟨i, file, same ▸ atIndex, path, fields⟩

/-- The physical inputs of the selected certificate also fix each package's dependency
aliases and its complete optional legacy geometry export. -/
theorem published_manifest_bindings {s : Subject} (valid : Valid s) {requireMain : Bool}
    (p : Publication s requireMain) (disk : p.req.input.root ≠ flatPackageId.source)
    {pkg : VastitasKernel.ResourceSource.Package} (member : pkg ∈ p.req.input.packages) :
    ManifestBindings.Corresponds s.sources pkg := by
  obtain ⟨layout, physical, bindings⟩ := ResourceSource.physical_manifest_bindings p.req disk
  have same := Except.ok.inj (physical.symm.trans valid.physical)
  exact same ▸ bindings pkg member

/-- Both SSA phases of a published module hold the indexed declarations of its
Core, which are those of the source, at one revision. -/
private theorem phases {s : Subject} {requireMain : Bool} (p : Publication s requireMain) :
    p.artifact.opt.env = (VastitasKernel.MidIR.PackageLink.core p.req).declarations.indexed ∧
    p.artifact.exe.env = (VastitasKernel.MidIR.PackageLink.core p.req).declarations.indexed ∧
    p.artifact.opt.revision = p.artifact.exe.revision := by
  obtain ⟨-, revision, exe, opt⟩ := ExactFlow.assembled_identity p.artifact.assembled
  exact ⟨opt.trans p.artifact.linked.environment, exe.trans p.artifact.linked.environment, revision⟩

/-- A physical implementation, classification or indexed family in a published program
resolves to the same entry in Core and both MidIR environments. Its source
layout, function revision and complete LLVM bytes belong to this certificate. -/
theorem published_indexed_definition {s : Subject} (valid : Valid s) {requireMain : Bool}
    (p : Publication s requireMain)
    {pkg : VastitasKernel.ResourceSource.Package} (hp : pkg ∈ p.req.input.packages)
    {m : VastitasKernel.ResourceSource.Module} (hm : m ∈ pkg.modules)
    {d : Indexed.Source.Declaration} (hd : d ∈ m.pureModule.declarations)
    (action : Indexed.Source.ResolveM Indexed.Entry)
    (selected : ResourceSource.Wire.definitionEntry? p.req.checked.pureProgram.compiler.input.body.index
      ⟨⟨pkg.id, m.pureModule.module.path⟩, d.name⟩ d.body = some action) :
    (∃ expected checked, EditSourceFiles.collect p.req.input = .ok expected ∧
      ExactModelSource.scanFiles s.sources p.req.input EditSourceFiles.relevant {edits := some expected} = .ok checked ∧
      FiniteSourceFiles.Corresponds s.sources checked.finiteSites
        ⟨pkg.id.source, m.pureModule.module.path, d.span, d.isPublic, FiniteSourceFiles.indexedSyntax d⟩) ∧
    (∃ entry, action.run' [] = .ok entry ∧ entry ∈ (VastitasKernel.MidIR.PackageLink.core p.req).declarations.indexed ∧
      entry ∈ p.artifact.opt.env ∧ entry ∈ p.artifact.exe.env) ∧
    p.artifact.opt.revision = s.revision ∧ p.artifact.exe.revision = s.revision ∧
    p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨expected, layout, checked, collected, physical, scan, _, site⟩ :=
    ResourceSource.physical_indexed_item p.req hp hm hd
  have same := Except.ok.inj (physical.symm.trans valid.physical)
  subst layout
  obtain ⟨entry, member, resolved⟩ := ResourceSource.resolved_physical_definition p.req hp hm hd action selected
  rw [← (PackageLink.core_source p.req).1] at member
  obtain ⟨opt, exe, rev⟩ := phases p
  exact ⟨⟨expected, checked, collected, scan, site⟩, ⟨entry, resolved, member, opt.symm ▸ member, exe.symm ▸ member⟩,
    rev.trans p.revision, p.revision, (corresponds valid p).1⟩

/-- A published program retains the ordered, resolved package cases in
its Core declaration table. Its source layout, function revision and emitted
bytes all belong to that same publication. -/
theorem published_indexed_package {s : Subject} (valid : Valid s) {requireMain : Bool}
    (p : Publication s requireMain)
    {pkg : VastitasKernel.ResourceSource.Package} (hp : pkg ∈ p.req.input.packages)
    {m : VastitasKernel.ResourceSource.Module} (hm : m ∈ pkg.modules)
    {d : Indexed.Source.Declaration} (hd : d ∈ m.pureModule.declarations)
    {cases : List Indexed.Source.PackageShape} (body : d.body = .package cases) :
    let scope := (⟨pkg.id, m.pureModule.module.path⟩ : Namespace.Scope)
    let index := p.req.checked.pureProgram.compiler.input.body.index
    (∃ expected checked, EditSourceFiles.collect p.req.input = .ok expected ∧
      ExactModelSource.scanFiles s.sources p.req.input EditSourceFiles.relevant {edits := some expected} = .ok checked ∧
      FiniteSourceFiles.Corresponds s.sources checked.finiteSites
        ⟨pkg.id.source, scope.path, d.span, d.isPublic, .indexedHeader "package" d.name (FiniteSourceFiles.packageFields cases)⟩) ∧
    (∃ entry ∈ (VastitasKernel.MidIR.PackageLink.core p.req).declarations.packages,
      ((do return ⟨⟨scope, d.name⟩, ← cases.mapM (Indexed.Source.resolveShape index scope)⟩) :
        Indexed.Source.ResolveM Indexed.Core.NamedPackage).run' [] = .ok entry) ∧
    p.artifact.opt.revision = s.revision ∧ p.artifact.exe.revision = s.revision ∧
    p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨⟨expected, layout, checked, collected, physical, scan, site⟩, member⟩ :=
    ResourceSource.physical_indexed_package p.req hp hm hd body
  have same := Except.ok.inj (physical.symm.trans valid.physical)
  subst layout
  rw [← (PackageLink.core_source p.req).2] at member
  exact ⟨⟨expected, checked, collected, scan, site⟩, member,
    (phases p).2.2.trans p.revision,
    p.revision, (corresponds valid p).1⟩

/-- A published primitive retains its elaborated binding even when reverse
compilation appends generated primitives. Both nominal lookups and the bytes
are from the same physical program and checked function revision. -/
theorem published_indexed_primitive {s : Subject} (valid : Valid s) {requireMain : Bool}
    (p : Publication s requireMain)
    {pkg : VastitasKernel.ResourceSource.Package} (hp : pkg ∈ p.req.input.packages)
    {m : VastitasKernel.ResourceSource.Module} (hm : m ∈ pkg.modules)
    {d : Indexed.Source.Declaration} (hd : d ∈ m.pureModule.declarations)
    {binding : Indexed.Source.Primitive} (body : d.body = .primitive binding) :
    let owner : Indexed.DeclId := ⟨⟨pkg.id, m.pureModule.module.path⟩, d.name⟩
    let resolved := p.req.checked.pureProgram.authority.headers.declarations.resolved
    (∃ expected checked, EditSourceFiles.collect p.req.input = .ok expected ∧
      ExactModelSource.scanFiles s.sources p.req.input EditSourceFiles.relevant {edits := some expected} = .ok checked ∧
      FiniteSourceFiles.Corresponds s.sources checked.finiteSites
        ⟨pkg.id.source, owner.scope.path, d.span, d.isPublic, .indexedPrimitive d.name binding⟩) ∧
    Indexed.Source.lower p.req.input.pureProgram.source.headers = .ok resolved ∧
    (∃ value, resolved.declarations.primitive? owner = some value ∧
      (VastitasKernel.MidIR.PackageLink.core p.req).declarations.primitive? owner = some value) ∧
    p.artifact.opt.revision = s.revision ∧ p.artifact.exe.revision = s.revision ∧
    p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨⟨expected, layout, checked, collected, physical, scan, site⟩, lowered, entry, member, owner⟩ :=
    ResourceSource.physical_indexed_primitive p.req hp hm hd body
  have same := Except.ok.inj (physical.symm.trans valid.physical)
  subst layout
  have resolved := (IndexedReverseCore.elaborated_primitive p.req.checked.pureProgram member).1
  have returned := IndexedReverseCore.primitive_lookup
    (VastitasKernel.MidIR.PackageLink.passes p.req).compiled.core.typed.declarations.unique
    ((PackageLink.core_declarations p.req).2.2 entry member)
  exact ⟨⟨expected, checked, collected, scan, site⟩, lowered,
    ⟨entry.binding, owner ▸ resolved, owner ▸ returned⟩,
    (phases p).2.2.trans p.revision,
    p.revision, (corresponds valid p).1⟩

/-- Publication retains each indexed value under its physical source owner in
the elaborated table, Core and both MidIR phases, with the full LLVM bytes. -/
theorem published_indexed_value {s : Subject} (valid : Valid s) {requireMain : Bool}
    (p : Publication s requireMain)
    {pkg : VastitasKernel.ResourceSource.Package} (hp : pkg ∈ p.req.input.packages)
    {m : VastitasKernel.ResourceSource.Module} (hm : m ∈ pkg.modules)
    {d : Indexed.Source.Declaration} (hd : d ∈ m.pureModule.declarations)
    (indexed : d.body.category = 0) :
    let owner : Indexed.DeclId := ⟨⟨pkg.id, m.pureModule.module.path⟩, d.name⟩
    let resolved := p.req.checked.pureProgram.authority.headers.declarations.resolved
    (∃ expected checked, EditSourceFiles.collect p.req.input = .ok expected ∧
      ExactModelSource.scanFiles s.sources p.req.input EditSourceFiles.relevant {edits := some expected} = .ok checked ∧
      FiniteSourceFiles.Corresponds s.sources checked.finiteSites
        ⟨pkg.id.source, owner.scope.path, d.span, d.isPublic, (FiniteSourceFiles.indexedSyntax d)⟩) ∧
    Indexed.Source.lower p.req.input.pureProgram.source.headers = .ok resolved ∧
    (∃ value, Indexed.lookup resolved.declarations.indexed owner = some value ∧
      Indexed.lookup (VastitasKernel.MidIR.PackageLink.core p.req).declarations.indexed owner = some value ∧
      Indexed.lookup p.artifact.opt.env owner = some value ∧ Indexed.lookup p.artifact.exe.env owner = some value) ∧
    p.artifact.opt.revision = s.revision ∧ p.artifact.exe.revision = s.revision ∧
    p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨⟨expected, layout, checked, collected, physical, scan, site⟩, lowered, entry, member, owner⟩ :=
    ResourceSource.physical_indexed_value p.req hp hm hd indexed
  have same := Except.ok.inj (physical.symm.trans valid.physical)
  subst layout
  have resolved := (IndexedReverseCore.elaborated_indexed p.req.checked.pureProgram member).1
  have returned := resolved
  rw [← (PackageLink.core_declarations p.req).1] at returned
  obtain ⟨opt, exe, -⟩ := phases p
  exact ⟨⟨expected, checked, collected, scan, site⟩, lowered,
    ⟨entry.declaration, owner ▸ resolved, owner ▸ returned,
      by rw [opt]; exact owner ▸ returned, by rw [exe]; exact owner ▸ returned⟩,
    (phases p).2.2.trans p.revision,
    p.revision, (corresponds valid p).1⟩

/-- A metric, evidence or frame in a published program has the same completed
value under its source owner in elaboration, Core and both MidIR environments. -/
theorem published_metric_or_frame {s : Subject} (valid : Valid s) {requireMain : Bool}
    (p : Publication s requireMain)
    {pkg : VastitasKernel.ResourceSource.Package} (hp : pkg ∈ p.req.input.packages)
    {m : VastitasKernel.ResourceSource.Module} (hm : m ∈ pkg.modules)
    {d : Indexed.Source.Declaration} (hd : d ∈ m.pureModule.declarations)
    (selected : FiniteSourceFiles.metricOrFrame d.body = true) :
    let owner : Indexed.DeclId := ⟨⟨pkg.id, m.pureModule.module.path⟩, d.name⟩
    let resolved := p.req.checked.pureProgram.authority.headers.declarations.resolved
    (∃ expected checked, EditSourceFiles.collect p.req.input = .ok expected ∧
      ExactModelSource.scanFiles s.sources p.req.input EditSourceFiles.relevant {edits := some expected} = .ok checked ∧
      FiniteSourceFiles.Corresponds s.sources checked.finiteSites
        ⟨pkg.id.source, owner.scope.path, d.span, d.isPublic, .indexedMetricOrFrame d⟩) ∧
    Indexed.Source.lower p.req.input.pureProgram.source.headers = .ok resolved ∧
    (∃ value, Indexed.lookup resolved.declarations.indexed owner = some value ∧
      Indexed.lookup (VastitasKernel.MidIR.PackageLink.core p.req).declarations.indexed owner = some value ∧
      Indexed.lookup p.artifact.opt.env owner = some value ∧ Indexed.lookup p.artifact.exe.env owner = some value) ∧
    p.artifact.opt.revision = s.revision ∧ p.artifact.exe.revision = s.revision ∧
    p.text.toUTF8.data.toList = s.bytes := by
  have shape := FiniteSourceFiles.metricOrFrame_syntax d selected
  simpa only [shape.1] using published_indexed_value valid p hp hm hd shape.2

/-- A published program retains every physically written finite declaration in
both SSA environments, even when the entry never calls the declaration. -/
theorem published_finite_declaration {s : Subject} (valid : Valid s) {requireMain : Bool}
    (p : Publication s requireMain)
    {pkg : VastitasKernel.ResourceSource.Package} (hp : pkg ∈ p.req.input.packages)
    {m : VastitasKernel.ResourceSource.Module} (hm : m ∈ pkg.modules)
    {d : Indexed.Source.Declaration} (hd : d ∈ m.pureModule.declarations)
    (finite : (FiniteSourceFiles.form d).isSome = true) :
    let owner : Indexed.DeclId := ⟨⟨pkg.id, m.pureModule.module.path⟩, d.name⟩
    let decls := ResourceSource.Wire.finiteDeclarations p.req.input
    let index := p.req.checked.pureProgram.compiler.input.body.index
    let graphs := Indexed.Source.graphSources decls
    (∃ expected checked, EditSourceFiles.collect p.req.input = .ok expected ∧
      ExactModelSource.scanFiles s.sources p.req.input EditSourceFiles.relevant {edits := some expected} = .ok checked ∧
      FiniteSourceFiles.Corresponds s.sources checked.finiteSites
        ⟨pkg.id.source, owner.scope.path, d.span, d.isPublic, FiniteSourceFiles.indexedSyntax d⟩) ∧
    ResourceSource.Wire.resolveFiniteEntries index decls =
      .ok (ResourceSource.Wire.coreFiniteEntries p.artifact.exe.env) ∧
    (∃ cache entry, (Indexed.Source.buildProjectionCache index graphs decls).run' [] = .ok cache ∧
      ResourceSource.Wire.resolveFiniteEntry index graphs cache (owner, d) = .ok entry ∧
      entry ∈ (VastitasKernel.MidIR.PackageLink.core p.req).declarations.indexed ∧
      entry ∈ p.artifact.opt.env ∧ entry ∈ p.artifact.exe.env) ∧
    p.artifact.opt.revision = s.revision ∧ p.artifact.exe.revision = s.revision ∧
    p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨⟨expected, layout, checked, collected, physical, scan, site⟩, cache, entry, built, resolved, member⟩ :=
    ResourceSource.physical_finite_entry p.req hp hm hd finite
  have same := Except.ok.inj (physical.symm.trans valid.physical)
  subst layout
  have same := (PackageLink.core_source p.req).1
  rw [← same] at member
  obtain ⟨opt, exe, rev⟩ := phases p
  exact ⟨⟨expected, checked, collected, scan, site⟩,
    by rw [exe, same]; exact ResourceSource.finite_inventory p.req,
    ⟨cache, entry, built, resolved, member, opt.symm ▸ member, exe.symm ▸ member⟩,
    rev.trans p.revision, p.revision, (corresponds valid p).1⟩

open VastitasKernel.Indexed in
/-- A finite lookup of any published function, called or not, reads one table
of the module at the same position. The table is the function of all nominal
rows of the lookup, whose owner is a physical declaration. For each input tuple
of the domain the printed instructions load the ordinal of its row. For any
words they compute the model of the lookup. -/
theorem published_lookup {s : Subject} (valid : Valid s) {requireMain : Bool} (p : Publication s requireMain)
    {i pc place : Nat} {f : MidIR.Function .execution} {b : MidIR.Block .execution} {op : MidIR.Op .execution}
    {site : FiniteLookup} (atFunction : p.artifact.exe.functions[i]? = some f)
    (atBlock : f.blocks[pc]? = some b) (atOp : b.ops[place]? = some op) (is : op.code = .lookupOrdinal site) :
    ∃ body blk index args table, ∃ plan : FiniteLookup.Plan p.artifact.exe.env site,
      s.code.functions[i]? = some body ∧ body.blocks[pc]? = some blk ∧
      blk.ops[place]? = some (.lookup index args) ∧ s.code.tables[index]? = some table ∧
      table.dims = plan.domains.map List.length ∧ plan.dense? = some table.rows ∧
      p.artifact.exe.env = (MidIR.PackageLink.core p.req).declarations.indexed ∧
      (∃ d, lookup p.artifact.exe.env (site.category.getD site.table) = some d ∧
        FiniteLookupOrigin.OwnerMatches site plan.rows d ∧
        ResourceSource.PhysicalFiniteOrigin p.req ⟨site.category.getD site.table, d⟩) ∧
      (∀ digits key tag out, FiniteLookup.decodeKey plan.domains digits = some key →
        plan.atKey key = some tag → plan.range.idxOf? tag = some out →
        LLVM.TableLoad.run table.dims table.rows (digits.map Nat.toUInt32) = some out.toUInt32) ∧
      (∀ words : List UInt32, words.length = table.dims.length →
        ∃ n : UInt32, LLVM.TableLoad.run table.dims table.rows words = some n ∧
          table.lookup (words.map fun w => .natural w.toNat) = some (.natural n.toNat)) ∧
      p.artifact.exe.revision = s.revision ∧ p.text.toUTF8.data.toList = s.bytes := by
  obtain ⟨-, data, -, functions⟩ := FlowRefinement.translate_module p.artifact.lowered
  rw [p.graph] at data functions
  obtain ⟨body, atBody, lowered⟩ := Support.mapM_some_getElem? (Support.array_list_mapM functions)
    (index := i) (by simpa using atFunction)
  simp only [LLVM.ExactFlow.translateFn, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at lowered
  obtain ⟨_, _, extra, _, _, _, blocks, mapped, _, _, rfl⟩ := lowered
  obtain ⟨blk, atBlk, made⟩ := Support.mapM_some_getElem? (Support.array_list_mapM mapped)
    (index := pc) (a := (b, pc)) (by simp [atBlock])
  simp only [LLVM.ExactFlow.translateBlock, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at made
  obtain ⟨_, _, _, _, _, _, ops, opsMade, _, _, rfl⟩ := made
  obtain ⟨out, atOut, step⟩ := Support.mapM_some_getElem? opsMade (index := place) (by simpa using atOp)
  simp only [Option.bind_eq_some_iff] at step
  obtain ⟨args, _, step⟩ := step
  simp only [is, LLVM.ExactFlow.translateOp, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at step
  obtain ⟨index, found, rfl⟩ := step
  obtain ⟨table, made, atTable⟩ := (data f).lookups found
  simp only [LLVM.ExactFlow.finiteTable?, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at made
  obtain ⟨plan, _, rows, dense, rfl⟩ := made
  have typed := valid.typed
  simp only [LLVM.ExactFlow.Code.valid, LLVM.ExactFlow.Code.validFrame, LLVM.ExactFlow.Code.validTables,
    Bool.and_eq_true, List.all_eq_true] at typed
  have checked := typed.1.1.1.1.1.1.1.1.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? atTable))
  have core := (phases p).2.1
  exact ⟨_, _, index, args, _, plan, by simpa using atBody, by simpa using atBlk, atOut, atTable, rfl, dense,
    core, FiniteLookupOrigin.physical_authority p.req (core.trans (PackageLink.core_source p.req).1) plan,
    fun _ _ _ _ input row ordinal => TableLoad.lookup_loads plan dense checked input row ordinal,
    fun _ arity => TableLoad.lookup_exact checked arity,
    p.revision, (corresponds valid p).1⟩

end VastitasOracle.FlowCertificate
