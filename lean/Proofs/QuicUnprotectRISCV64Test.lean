import Proofs.QuicUnprotectRISCV64Local

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

structure Tested (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 42
  sp : HasWord t 2 (stack s)
  key : HasWord t 9 (keys s)
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  length : HasWord t 20 (total s)
  scratch : HasWord t 22 (work s)
  status : HasWord t 10 3
  minimum : HasWord t 5 20
  slots : Slots p s t
  init : Native.Initialized t
  same : ∀ a, ¬within (stack s) 128 a → (view p t).byteAt a = (view p s).byteAt a

def testLog (base : Address) (s : RAMMachine) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++
  [quiet base 28,quiet base 30,quiet base 32,quiet base 34,quiet base 36,quiet base 38,quiet base 40]

theorem testPath (e : Entry p base s perm) :
    ∃ t, Path base s (testLog base s) t ∧ Tested p base s t := by
  obtain ⟨v,run,h⟩ := pushAll (i:=13) e (by decide)
  obtain ⟨p28,a30⟩ := h.pos.addReg e (zero _) h.arg0 (.inl rfl)
    (.inr (valid 10 (by decide))) 9 (valid 9 (by decide)) site28
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p28 a30
  obtain ⟨p30,a32⟩ := a30.addReg e (zero _) (carried a30 h.arg1 (by decide)) (.inl rfl)
    (.inr (valid 11 (by decide))) 18 (valid 18 (by decide)) site30
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p30 a32
  obtain ⟨p32,a34⟩ := a32.addReg e (zero _) (carried a32 (carried a30 h.arg2 (by decide)) (by decide)) (.inl rfl)
    (.inr (valid 12 (by decide))) 19 (valid 19 (by decide)) site32
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p32 a34
  obtain ⟨p34,a36⟩ := a34.addReg e (zero _) (carried a34 (carried a32 (carried a30 h.arg3 (by decide)) (by decide)) (by decide)) (.inl rfl)
    (.inr (valid 13 (by decide))) 20 (valid 20 (by decide)) site34
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p34 a36
  obtain ⟨p36,a38⟩ := a36.addReg e (zero _) (carried a36 (carried a34 (carried a32 (carried a30 h.arg4 (by decide)) (by decide)) (by decide)) (by decide)) (.inl rfl)
    (.inr (valid 14 (by decide))) 22 (valid 22 (by decide)) site36
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p36 a38
  obtain ⟨p38,a40⟩ := a38.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 3 site38
  obtain ⟨p40,a42⟩ := a40.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 20 site40
  exact ⟨_,run.trans (p28.trans (p30.trans (p32.trans (p34.trans (p36.trans (p38.trans p40)))))),a42,
    (carried a42 (carried a40 (carried a38 (carried a36 (carried a34 (carried a32 (carried a30 h.sp (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a42 (carried a40 (carried a38 (carried a36 (carried a34 (carried a32 (written a30 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a42 (carried a40 (carried a38 (carried a36 (carried a34 (written a32 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a42 (carried a40 (carried a38 (carried a36 (written a34 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a42 (carried a40 (carried a38 (written a36 (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a42 (carried a40 (written a38 (by decide)) (by decide)) (by decide)),
    (carried a42 (written a40 (by decide)) (by decide)),
    (written a42 (by decide)),
    h.slots,(initializedSet (initializedSet (initializedSet (initializedSet (initializedSet (initializedSet (initializedSet h.init))))))),h.same e⟩

end Quic.Unprotect.RISCV64
