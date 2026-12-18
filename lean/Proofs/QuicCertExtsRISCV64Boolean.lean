import Proofs.QuicCertExtsRISCV64Critical

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

def booleanLog (b : Buffers) (first : Nat) (x : Input) :=
  if x.size = 1 then
    let test := checkSizeLog b ++ checkFFLog b first
    if x.data.toList = [255] then test ++ criticalFlagLog b else test
  else checkSizeLog b

theorem booleanBound (b : Buffers) (first : Nat) (x : Input) :
    (booleanLog b first x).length ≤ 8 := by
  have a : (checkSizeLog b).length = 2 := rfl
  have c : (checkFFLog b first).length = 4 := rfl
  have r : (criticalFlagLog b).length = 2 := rfl
  unfold booleanLog
  split
  · dsimp only
    split <;> simp only [List.length_append] <;> omega
  · omega

theorem boolean (e : Loaded load a) {f : Der.Value}
    (w : Window a.b (original a) first f.content) (small : f.content.size ≤ 2048)
    (tag1 : f.tag = 1) (c : Pending a s 340 d i false)
    (vals : Values s f.tag.toNat first (first+f.content.size)) (one : HasWord s 5 1) :
    ∃ t, Runs a (booleanLog a.b first f.content) s t ∧
      Scoped .linuxRV a.b (booleanLog a.b first f.content) ∧
      Work .linuxRV a.b (bytes a s) (bytes a t) ∧
      (if criticalOK f then Pending a t (prepOffset .octets 0) d (first+f.content.size) true
        else Live a t 562) := by
  obtain ⟨u,test,eq,checked,fields⟩ := checkSize e c vals small one
  have len : f.content.data.toList.length = f.content.size := Array.length_toList
  unfold booleanLog
  by_cases singleton : f.content.size = 1
  · rw [if_pos singleton]
    rw [if_neg (fun ne => ne singleton)] at checked
    have pos : 0 < f.content.size := by omega
    let v := f.content[0]'pos
    have bytesEq : f.content.data.toList = [v] := by
      apply List.ext_getElem
      · rw [len,singleton];rfl
      · intro j hj hk
        have zero : j = 0 := by simp at hk;omega
        subst j
        rw [Array.getElem_toList];rfl
    have sample : Sample a.b (original a) first v := w.sample pos
    obtain ⟨r,read,same,after,got⟩ := checkFF e checked fields sample
    have run := test.append read
    have scope := (checkSizeScope e).append (checkFFScope e sample.fits)
    have good : criticalOK f ↔ v = 255 := by simp [criticalOK,tag1,bytesEq]
    by_cases yes : v = 255
    · rw [if_neg (fun ne => ne yes)] at after
      obtain ⟨t,set,work,out⟩ := criticalFlag e after got
      have accepted := good.mpr yes
      simp only [accepted,if_true,bytesEq,yes]
      rw [same,eq] at work
      exact ⟨t,run.append set,scope.append (criticalFlagScope e),work,out⟩
    · rw [if_pos yes] at after
      have notOK := mt good.mp yes
      simp only [notOK,bytesEq,List.cons.injEq,yes,false_and,if_false]
      refine ⟨r,run,scope,?_,after.ready.active⟩
      rw [same,eq];exact ChangedWithin.refl _ _ _
  · rw [if_neg singleton]
    rw [if_pos singleton] at checked
    have bad : ¬criticalOK f := by
      intro ok
      rw [ok.2] at len
      exact singleton len.symm
    simp only [bad,if_false]
    refine ⟨u,test,checkSizeScope e,?_,checked.ready.active⟩
    rw [eq];exact ChangedWithin.refl _ _ _

end Quic.CertExts.RISCV64
