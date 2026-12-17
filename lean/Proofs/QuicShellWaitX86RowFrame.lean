import Proofs.QuicShellWaitX86Four



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def Slice (a : Word) (n : Nat) (x : Word) := ∃ j < n, x = plus a j

def makeRow (os : OS) (m : Mem) (a fd : Word) :=
  if os = .windows then (m.writeSize .q a fd).writeSize .d (a+8) 256
  else (m.writeSize .d a (Value.trunc .d fd)).writeSize .d (a+4) 1

theorem makeFrame (os : OS) (m : Mem) (a fd : Word) :
    MemoryFrame (Slice a (Wait.stride os)) m (makeRow os m a fd) := by
  unfold makeRow Wait.stride
  split
  · refine MemoryFrame.trans (MemoryFrame.word _ _ _ ?_) (writeFour _ _ _ ?_)
    · exact fun j hj => ⟨j,by omega,rfl⟩
    · exact fun j hj => ⟨8+j,by omega,by simp [plus,BitVec.ofNat_add,BitVec.add_assoc]⟩
  · refine MemoryFrame.trans (writeFour _ _ _ ?_) (writeFour _ _ _ ?_)
    · exact fun j hj => ⟨j,by omega,rfl⟩
    · exact fun j hj => ⟨4+j,by omega,by simp [plus,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem sliceAfter (a : Word) (d : Nat) (hd : d ≤ 8) (j : Nat) (hj : j < d) :
    ¬ Slice (a+BitVec.ofNat 64 d) 4 (a+BitVec.ofNat 64 j) := by
  rintro ⟨k,hk,eq⟩
  apply offsetAway (a := a) (i := j) (j := d+k) (by omega) (by omega) (by omega)
  simpa only [plus,BitVec.ofNat_add,BitVec.add_assoc] using eq

theorem makeRead (os : OS) (m : Mem) (a fd : Word) :
    let z := makeRow os m a fd
    Wait.Row os (z.readSize .q) (fun v => (z.readSize .d v).setWidth 32) a fd := by
  dsimp only [makeRow,Wait.Row]
  split
  · have fr := writeFour (A := Slice (a+8) 4) (m.writeSize .q a fd) (a+8) 256
      (fun j hj => ⟨j,hj,rfl⟩)
    exact ⟨(MemoryFrame.read64 fr _ (sliceAfter a 8 (by decide))).trans
      (Quic.DerIntGet.X86_64.readWordWrite _ _ _),readFour _ _ _⟩
  · have fr := writeFour (A := Slice (a+4) 4)
      (m.writeSize .d a (Value.trunc .d fd)) (a+4) 1 (fun j hj => ⟨j,hj,rfl⟩)
    refine ⟨(keepFour fr _ (sliceAfter a 4 (by decide))).trans ?_,readFour _ _ _⟩
    rw [readFour]
    apply BitVec.eq_of_toNat_eq
    change (fd &&& 4294967295#64).toNat % 2^32 = _
    rw [BitVec.toNat_and]
    change (fd.toNat &&& (2^32-1)) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]
    rfl

end Quic.ShellTime.X86_64.WaitProof
