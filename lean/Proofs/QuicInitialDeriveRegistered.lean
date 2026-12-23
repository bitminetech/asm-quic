import Proofs.QuicInitialDeriveAllocation
import Expected.QuicInitialDeriveRegistered
import Proofs.QuicPut24Contract

namespace Quic.InitialDerive.Registered
open Quic.Baseline Quic.Put24.Contract

open Quic.HkdfExtract (Addr within)

open Quic.ExpandLabel (Span collect_size)

theorem different (p : Args) (n : Nat) (b : BitVec 8) (nz : n ≠ 0) :
    input p n (fun _ => b) ≠ input p n (fun _ => b+1) := by
  intro eq
  have first := congrArg (fun xs : List UInt8 => xs[0]?) eq
  have pos : 0 < n := Nat.pos_of_ne_zero nz
  dsimp only at first
  rw [List.getElem?_eq_getElem (by rw [inputSize];exact pos),
    List.getElem?_eq_getElem (by rw [inputSize];exact pos)] at first
  simp only [input,Quic.ExpandLabel.collect,List.getElem_map,Option.some.injEq] at first
  have bad : b = b+1 := congrArg UInt8.toBitVec first
  bv_omega

theorem sampleValid (extent : Nat) : Buffers 0x20000 extent sample := by
  have small (a : Addr) (k : Nat) (fit : a.toNat + k ≤ 0x20000) : Span 0x20000 extent a k := by
    refine ⟨by omega,?_⟩
    intro p h g
    unfold within at h g
    change 131072 ≤ p.toNat ∧ _ at g
    omega
  have ok : Buffers 0x20000 extent sample := by
    refine ⟨small 0x11000 32 (by decide),small 0x10000 96 (by decide),
      small 0x12000 60 (by decide),?_⟩
    intro a h
    simp [sample,within] at h ⊢
    omega
  exact ok

theorem workspaceValid {extent depth shift k : Nat} (g : Allocation 0x20000 extent depth shift k) :
    Workspaces depth shift k := fun side =>
  ⟨g.expandArgs (sampleValid extent) side,g.deriveArgs (sampleValid extent) side⟩

theorem samples (m : Model) : Samples m := by
  refine ⟨workspaceValid (x86Layout ⟨by decide,by decide⟩),
    workspaceValid (armLayout ⟨by decide,by decide⟩),
    workspaceValid (riscvLayout ⟨by decide,by decide⟩),?_⟩
  intro n hn b
  dsimp only
  exact ⟨sampleValid m.depth,inputSize _ _ _,different _ _ _,size _⟩

theorem implement (m : Model) (geo : PlacementOK m)
    (sites : ∀ slide, Targets m (linkMap m.profile) slide)
    (limits : Limits m) (refl : ∀ s, m.visible s s) (pair : Paired m) : Equal (requirements m) := by
  have load : Relocated m := ⟨direct_target_after_slide _,sites⟩
  have total : Total m := by
    intro base s e
    obtain ⟨t,h,_⟩ := pair base s s e e (refl s)
    exact ⟨t,h⟩
  have timing : Timing m := by
    intro price base a b ea eb pub
    obtain ⟨t,h,k⟩ := pair base a b ea eb pub
    exact ⟨t,t,h,k,rfl⟩
  exact equal_of_evidence _ ⟨load,geo⟩ total ⟨limits,samples m⟩ total ⟨total,pair⟩ total total
    ⟨total,limits⟩ total ⟨total,limits⟩ pair ⟨pair,total⟩ timing ⟨load,total⟩

end Quic.InitialDerive.Registered
