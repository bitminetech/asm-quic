import Proofs.QuicTPWriteFrame
import Proofs.QuicTPWriteBinding

namespace Quic.TPWrite.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.TPInt.Registered (stackRegion stackBytes slot inputRegions ranges)

variable {p : Profile} {b : Buffers}

def childStack (p : Profile) (b : Buffers) := stackRegion (target p) (b.childSP p)
def field (p : Profile) (b : Buffers) (i : Nat) := b.work p + BitVec.ofNat 64 i

namespace Geometry
variable (g : Geometry p b)
include g

omit g in
theorem work_eq (p : Profile) (b : Buffers) :
    b.work p = b.fp p + BitVec.ofNat 64 (offset p) := by cases p <;> rfl

theorem workFit {i n : Nat} (fit : i+n ≤ 64) (pos : 0 < n) (al : i % 8 = 0) :
    inside (b.scratch p) (field p b i) n ∧
    (field p b i).toNat = (b.fp p).toNat + (offset p + i) ∧
    (field p b i).toNat % 8 = 0 := by
  apply g.frameSlot (d := offset p+i) _ _ pos
  · cases p <;> simp [offset,al,Nat.add_mod]
  · rw [field,work_eq,BitVec.add_assoc,BitVec.ofNat_add]
  · cases p <;> simp only [frame,offset] <;> omega

theorem stackLayout :
    (childStack p b).base = b.stackBase p ∧
    (childStack p b).base.toNat + (childStack p b).size = (b.fp p).toNat := by
  have base : (childStack p b).base = b.stackBase p := by
    change b.childSP p - BitVec.ofNat 64 (stackBytes (target p)) = _
    have eq : stackBytes (target p) = nestedFrame p := by cases p <;> rfl
    rw [eq,Buffers.childSP,Buffers.fp,Buffers.stackBase,writable,
      BitVec.ofNat_add,BitVec.ofNat_add]
    bv_omega
  have size : (childStack p b).size = nestedFrame p + p.stack := by cases p <;> rfl
  refine ⟨base,?_⟩
  rw [base,g.stack_nat,size,g.fp_nat]
  have := g.below
  unfold writable at *
  omega

theorem stackLoan :
    inside (b.scratch p) (childStack p b).base (childStack p b).size := by
  have size : (childStack p b).size = nestedFrame p + p.stack := by cases p <;> rfl
  rw [inside,g.stackLayout.1,size]
  simp only [Buffers.scratch,writable]
  omega

theorem loanAway {i n : Nat} (fit : i+n ≤ 64) (pos : 0 < n) (al : i % 8 = 0) :
    (childStack p b).Disjoint ⟨field p b i,n⟩ := by
  intro v h j
  have := (g.workFit fit pos al).2.1
  have := g.stackLayout.2
  simp only [Region.Contains] at h j
  omega

theorem rights (l : TPInt.Registered.Load (target p)) (exec : Address → Prop)
    {body width writer : List UInt8}
    (code : ∀ pair ∈ ranges l body width writer,
      (Region.mk pair.1 pair.2.length).Disjoint (b.scratch p)) :
    TPInt.Registered.Geometry l (loan p b exec) (b.childSP p)
      (field p b 0) (field p b 8) (field p b 16) (field p b 32) body width writer := by
  have out := g.workFit (i := 32) (n := 32) (by decide) (by decide) (by decide)
  refine ⟨⟨?_,out.2.2⟩,?_,subvalid g.scratch g.stackLoan,subvalid g.scratch out.1,
    g.loanAway (by decide) (by decide) (by decide),?_,?_,?_⟩
  · rw [g.child_aligned]
    cases p <;> rfl
  · rw [g.child_nat,g.fp_nat]
    have := g.below
    rw [show stackBytes (target p) = nestedFrame p by cases p <;> rfl]
    unfold writable at *
    omega
  · have scalar (i : Nat) (lim : i+8 ≤ 32) (al : i%8 = 0) :
        let r : Region := ⟨field p b i,8⟩
        r.Valid ∧ r.base.toNat % 8 = 0 ∧ r.Disjoint (childStack p b) ∧
          r.Disjoint ⟨field p b 32,32⟩ ∧ ∀ v, r.Contains v → (b.scratch p).Contains v ∧
            (b.scratch p).Contains v := by
      have ok := g.workFit (i := i) (n := 8) (by omega) (by decide) al
      refine ⟨subvalid g.scratch ok.1,ok.2.2,
        fun v h k => g.loanAway (by omega) (by decide) al v k h,?_,
        fun v h => ⟨submem ok.1 h,submem ok.1 h⟩⟩
      intro v h k
      simp only [Region.Contains] at h k
      rw [ok.2.1] at h
      rw [out.2.1] at k
      omega
    intro r h
    simp only [inputRegions,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact scalar 0 (by decide) (by decide)
    · exact scalar 8 (by decide) (by decide)
    · exact scalar 16 (by decide) (by decide)
  · intro r h v hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    have own : (b.scratch p).Contains v := by
      rcases h with rfl|rfl
      · exact submem g.stackLoan hit
      · exact submem out.1 hit
    exact ⟨own,own⟩
  · intro pair h
    exact ⟨fun v a c => code _ h v a (submem g.stackLoan c),
      fun v a c => code _ h v a (submem out.1 c)⟩

end Geometry
end Quic.TPWrite.Registered
