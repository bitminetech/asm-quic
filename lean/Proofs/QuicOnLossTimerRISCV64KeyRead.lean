import Proofs.QuicOnLossTimerRISCV64KeyInit
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {v : Address}

def handshakeFlags (a : Invocation) :=
  wordAt (original a) (spaceBase a.b.connection .handshake)

structure KeyState (a : Invocation) (pc : Nat) (v : Address) (s : RAMMachine) : Prop where
  sel : Selection a pc 0 s
  value : HasWord s 5 (v)

theorem flagsWord (e : Loaded load a) {m : Bytes} (h : View a.b m (original a)) :
    Registered.Word .linuxRV a.b m (spaceBase a.b.connection .handshake) (handshakeFlags a) := by
  have word := h.field e.geometry .handshake (off := 0) (by decide) (by decide)
  dsimp only at word
  rw [show (spaceBase a.b.connection .handshake) + BitVec.ofNat 64 0 = spaceBase a.b.connection .handshake from BitVec.add_zero _] at word
  exact word

def readKeysLog (p : Buffers) : List Event :=
  [⟨p.entry + 250, 4, [(.read, spaceBase p.connection .handshake,8)]⟩]

theorem readKeysScope (e : Loaded load a) :
    Scoped .linuxRV a.b (readKeysLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 250) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, spaceBase a.b.connection .handshake,8) from (flagsWord e (fun _ _ => rfl)).scope))) ?_
  exact Scoped.empty

theorem readKeys (e : Loaded load a) (c : Selection a 250 0 s)
    (ptr : HasWord s 10 (spaceBase a.b.connection .handshake)) :
    ∃ z, Runs a (readKeysLog a.b) s z ∧ KeyState a 254 (handshakeFlags a) z := by
  have h := c.ready
  have w := flagsWord e h.view
  have p97 := h.here
  rw [e.caller] at p97
  have x97 : HasWord s 10 (spaceBase a.b.connection .handshake) := ptr
  have val97 : mappedBytes (mapping a s) (spaceBase a.b.connection .handshake) 8 = (handshakeFlags a) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r97,p98⟩ := one_load8 e p97 (by decide) (src := 10) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x97 0 rfl
    (spaceBase a.b.connection .handshake) (BitVec.add_zero _) ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val97] at r97 p98
  have see97 : reg s .x10 = spaceBase a.b.connection .handshake := by
    have val : s.regs.get? .x10 = some (spaceBase a.b.connection .handshake) := x97
    simp [reg,val]
  let u98 := regStep load.actualEntry 250 s 5 (handshakeFlags a)
  change At (a := a) load u98 254 at p98
  simp only [observe,e.width,see97,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at r97
  refine ⟨u98,?_,⟨⟨⟨(by rw [e.caller];exact p98),(h.sp).regKeep (by decide),
      h.bank,h.framed.mem p98.frame rfl⟩,
    h.view,(h.state).regKeep (by decide),(h.conn).regKeep (by decide)⟩,(c.value).regKeep (by decide)⟩,word_set (n := 5) (validReg _ (by decide)) _⟩
  unfold readKeysLog
  rw [e.entry];exact r97

end Quic.OnLossTimer.RISCV64
