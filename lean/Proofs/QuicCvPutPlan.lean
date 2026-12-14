import Proofs.QuicCvPutBaseline

namespace Quic.CvPut
open Quic.Baseline
open Quic.Put24.Contract (Profile)

inductive Action where
  | pure | size | role | pop | digest (i : Nat) | store (offset width : Nat)
  deriving DecidableEq

structure Site where
  pc : Nat
  width : Nat
  op : Action := .pure
  deriving DecidableEq

def Site.atKey (r : Site) (k : Public) : Access :=
  let a := atOffset k.entry r.pc
  match r.op with
  | .pure => ⟨a,r.width,none,none⟩
  | .size => ⟨a,r.width,some (k.output,8),none⟩
  | .role => ⟨a,r.width,some (k.role,8),none⟩
  | .pop => ⟨a,r.width,some (k.sp,8),none⟩
  | .digest i => ⟨a,r.width,some (atOffset k.hash i,1),none⟩
  | .store i w => ⟨a,r.width,none,some (atOffset k.output i,w)⟩

def Site.safe (n stack : Nat) (success : Bool) (r : Site) : Bool :=
  decide (0 < r.width ∧ r.pc+r.width ≤ n) &&
  match r.op with
  | .pure | .size | .role => true
  | .pop => stack == 8
  | .digest i => i < 32
  | .store i w => success && decide (8 ≤ i ∧ 0 < w ∧ i+w ≤ 154)

def events (k : Public) (xs : List Site) := xs.map (fun r => r.atKey k)

theorem siteSafe {p : Profile} {n k} (g : Geometry p n k) {r : Site}
    (h : Site.safe n p.stack (decide (requiredSize ≤ k.capacity)) r = true) :
    Safe p n k (r.atKey k) := by
  have hv : (codeRegion n k).Valid := g.validReads _ (by simp [readLoans])
  simp only [Site.safe,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨pos,limit⟩,h⟩ := h
  have fetch := within_offset hv (by change r.pc < n; omega) limit
  have pc : (r.atKey k).pc = atOffset k.entry r.pc := by cases r with | mk pc width op => cases op <;> rfl
  have width : (r.atKey k).width = r.width := by cases r with | mk pc width op => cases op <;> rfl
  unfold Safe
  rw [pc,width]
  refine ⟨pos,fetch,?_,?_⟩
  · intro a w read
    cases op : r.op <;> simp only [Site.atKey,op,Option.some.injEq,Prod.mk.injEq] at read
    all_goals first | contradiction | obtain ⟨rfl,rfl⟩ := read
    · exact Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)
    · simp [op] at h
      exact .inr (.inr (.inr (by simp [Within,stackRegion,h])))
    · rename_i i
      simp [op] at h
      exact .inr (.inr (.inl (within_offset
        (g.validReads (hashRegion k) (by simp [readLoans])) h h)))
  · intro a w write
    cases op : r.op <;> simp only [Site.atKey,op,Option.some.injEq,Prod.mk.injEq] at write
    all_goals try contradiction
    rename_i i len
    obtain ⟨rfl,rfl⟩ := write
    simp [op] at h
    obtain ⟨ok,lo,pos',top⟩ := h
    have he := onSuccess g ok
    have valid : (Region.mk k.output k.extent).Valid := g.validOutput
    refine ⟨ok,within_offset g.validOutput (by change i < k.extent; omega) (by change i+len ≤ k.extent; omega),?_⟩
    change (atOffset k.output 8).toNat ≤ (atOffset k.output i).toNat ∧
      (atOffset k.output i).toNat + len ≤ (atOffset k.output 8).toNat + 146
    rw [offset_nat valid (by omega : 8 < k.extent),offset_nat valid (by omega : i < k.extent)]
    omega

theorem eventsSafe {p : Profile} {n k} (g : Geometry p n k) {xs}
    (h : List.all xs (Site.safe n p.stack (decide (requiredSize ≤ k.capacity))) = true) :
    ∀ e ∈ events k xs, Safe p n k e := by
  intro e he
  obtain ⟨site,mem,rfl⟩ := List.mem_map.mp he
  exact siteSafe g (List.all_eq_true.mp h site mem)

end Quic.CvPut
