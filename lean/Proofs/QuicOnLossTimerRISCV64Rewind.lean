import Proofs.QuicOnLossTimerRISCV64UnackedSend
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

variable {r : SentRing}

def rewindLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 326, 2, [(.read, p.pnInput .linuxRV,8)]⟩,
   ⟨p.entry + 328, 4, [(.write, cursor p q,8)]⟩]

theorem rewindScope (e : Loaded load a) (q : Space) :
    Scoped .linuxRV a.b (rewindLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 326) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.pnInput .linuxRV,8) from .inr (.inr g.pnInput.read)))) ?_
  refine Scoped.cons (g.observed (d := 328) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, cursor a.b q,8) from .inl (g.cursor q)))) ?_
  exact Scoped.empty

theorem rewind (e : Loaded load a) (b : UnackedBack a q r s) (nonapp : q ≠ .application) :
    ∃ t, Runs a (rewindLog a.b q) s t ∧ Updated a t 332 (rewound a.b (original a) q r) := by
  have h := b.pending
  have c := h.current
  have g := e.geometry
  have out := g.pnInput
  have area := g.cursor q
  have bank : Saved a (bytes a s) := c.bank
  let value := (probeFields a.b (original a) q r).sent.toBitVec
  have writtenBank := bank.stateStore e area value
  have writtenView := c.view.written_both (cursor a.b q) value
  rw [rewound,if_neg nonapp]
  have p123 := c.here
  rw [e.caller] at p123
  have sp := c.sp
  have data : mappedBytes (mapping a s) (a.b.pnInput .linuxRV) 8 = value :=
    (mappedWord (m := bytes a s) out.fit rfl).trans b.result
  obtain ⟨r123,p124⟩ := one_load8 e p123 (by decide) (src := 2) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp 128 rfl _ (pnInputAddr a.b).symm
    ⟨by decide,out.aligned,.inr (.inr out.read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data] at r123 p124
  let u124 := regStep load.actualEntry 326 s 5 value
  change At (a := a) load u124 328 at p124
  have src : HasWord u124 5 value := word_set (validReg _ (by decide)) _
  have ptr : HasWord u124 21 (spaceBase a.b.connection q) := h.saved.regKeep (by decide)
  have al : (cursor a.b q).toNat % 8 = 0 :=
    (c.view.field g q (off := 384) (by decide) (by decide)).align
  have wr : canWrite a.b (cursor a.b q) 8 := ⟨by decide,al,.inl area⟩
  obtain ⟨r124,p125⟩ := one_store8 e p124 (by decide) (base := 21) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ value _ ptr src 384 rfl rfl wr al
  let t := storeStep load.actualEntry 328 u124 (a.physical (cursor a.b q)) 8 (value.setWidth 64)
  change At (a := a) load t 332 at p125
  obtain ⟨fr,eq⟩ := store_at e (s := u124) (c.framed.mem p124.frame rfl)
    p125.frame wr (w := value) (off := 328) rfl
  change bytes a t = written (bytes a s) _ _ at eq
  rw [←eq] at writtenBank writtenView
  have seen : reg u124 .x21 = spaceBase a.b.connection q := by
    have eq : u124.regs.get? .x21 = some (spaceBase a.b.connection q) := ptr
    simp [reg,eq]
  have path := r123.append r124
  simp only [observe,e.width,reg2 sp,seen,List.cons_append,List.nil_append] at path
  refine ⟨t,?_,⟨⟨?_,(sp.regKeep (by decide)).storeKeep,writtenBank,fr⟩,writtenView,
    (c.state.regKeep (by decide)).storeKeep,(c.conn.regKeep (by decide)).storeKeep⟩⟩
  · unfold rewindLog
    rw [e.entry,pnInputAddr];exact path
  · rw [e.caller];exact p125

end Quic.OnLossTimer.RISCV64
