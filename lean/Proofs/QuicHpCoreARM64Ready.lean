import Proofs.QuicHpCoreARM64Child
import Proofs.QuicHpCoreARM64Layout

namespace Quic.HpCore.ARM64
open Arm64 Quic.Baseline
open Quic.HpMask (zeroInput)
open Crypto.AES128CTR.ARM64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
variable {os : OS} {base : Address} {s t u v : State} {scope : BorrowScope}

def Outside (s : State) (program : Program) :=
  ∀ i, i < program.code.length → stackFree s (program.base + BitVec.ofNat 64 i)

structure Grants (os : OS) (base : Address) (s : State) (scope : BorrowScope) : Prop where
  code : CtrCodeLoaded (childPC os base) s.mem
  immutable : ∀ r : CtrRoutine, Outside s (r.program (childPC os base))
  literals : CtrLiteralsLoaded (childPC os base) s.mem
  table : Outside s (literalProgram (childPC os base))
  permissions : ScopedPermissions scope s.mem
  access : ∀ c : State, c.sp = staging s → reg c 0 = reg s 0 →
    reg c 1 = staging s+80 → reg c 2 = staging s → reg c 3 = staging s+40 →
    wrapperPayloadOffset c = 24 → inputCount c = 16 → outputCapacity c = 40 →
    (∀ a, c.mem.perm a = s.mem.perm a) →
    (∀ a width, s.mem.canRead a width = true → c.mem.canRead a width = true) →
    WrapperSuccessRegions c 40 40

abbrev keyBytes (s : State) := read16 s.mem.read8 (reg s 0)
abbrev sampleBytes (s : State) := read16 s.mem.read8 (reg s 1)

structure Prepared (os : OS) (base : Address) (s t : State) (scope : BorrowScope) : Prop where
  regions : WrapperSuccessRegions t 40 40
  pc : t.pc = CtrRoutine.wrapper.address (childPC os base)
  live : t.status = .Running
  code : CtrCodeLoaded (childPC os base) t.mem
  literals : CtrLiteralsLoaded (childPC os base) t.mem
  permissions : ScopedPermissions scope t.mem
  count : inputCount t = 16
  capacity : outputCapacity t = 40
  offset : wrapperPayloadOffset t = 24
  input : Crypto.HMACSHA256.EncodedByteList t.mem (reg t 2) zeroInput
  keyAt : ∀ i : Fin 16, t.mem.read8 (reg t 0 + BitVec.ofNat 64 i.val) = (keyBytes s)[i].toBitVec
  sampleAt : ∀ i : Fin 16, t.mem.read8 (reg t 1 + BitVec.ofNat 64 i.val) = (sampleBytes s)[i].toBitVec

theorem Issued.ready (h : Issued os base s t) (e : Entry os base s) (g : Grants os base s scope) :
    Prepared os base s t scope := by
  obtain ⟨enc,cap,k,c⟩ := h.inputs e
  have keep := h.fixed.stable.keep
  refine ⟨g.access t h.sp h.key h.sample h.input h.output h.layout.start h.layout.count cap keep.perm keep.readable,
    h.pc.trans (BitVec.add_zero _).symm,h.live,?_,?_,g.permissions.transport keep.perm,h.layout.count,
    cap,h.layout.start,enc,?_,?_⟩
  · intro r
    exact codeLoaded_of_cells (g.code r) (fun i hi => h.fixed.unchanged _ (g.immutable r i hi))
  · exact codeLoaded_of_cells g.literals (fun i hi => h.fixed.unchanged _ (g.table i hi))
  · intro i
    change _ = (keyBytes s)[i.val].toBitVec
    rw [keyBytes,read16,Vector.getElem_ofFn]
    exact k i
  · intro i
    change _ = (sampleBytes s)[i.val].toBitVec
    rw [sampleBytes,read16,Vector.getElem_ofFn]
    exact c i

theorem Prepared.room (h : Prepared os base s t scope) :
    24 + (inputCount t).toNat ≤ (outputCapacity t).toNat := by
  rw [h.count,h.capacity];decide

theorem Issued.public (h : Issued os base s t) (j : Issued os base u v) (same : Public s u) :
    WrapperPublic t v := by
  have sp : staging s = staging u := by unfold staging; rw [same.1]
  refine ⟨⟨h.pc.trans j.pc.symm,h.sp.trans (sp.trans j.sp.symm),?_⟩,h.layout.count.trans j.layout.count.symm,
    h.layout.capacity.trans j.layout.capacity.symm,h.layout.start.trans j.layout.start.symm⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact h.key.trans (same.2.1.trans j.key.symm)
  · exact h.sample.trans ((congrArg (· + 80) sp).trans j.sample.symm)
  · exact h.input.trans (sp.trans j.input.symm)
  · exact h.output.trans ((congrArg (· + 40) sp).trans j.output.symm)
  · exact h.ret.trans j.ret.symm

theorem Prepared.public {other : BorrowScope} (p : Prepared os base s t scope) (q : Prepared os base u v other)
    (same : WrapperPublic t v) : wrapperSuccessEvents t = wrapperSuccessEvents v :=
  wrapper_success_public_of_regions p.regions q.regions (keyBytes s) (keyBytes u) same p.pc p.room p.keyAt
    q.keyAt p.live q.live p.code q.code p.literals q.literals

#print axioms Issued.ready
#print axioms Prepared.public

end Quic.HpCore.ARM64
