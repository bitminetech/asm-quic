import Proofs.QuicOnLossTimerRISCV64Focus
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

def setFlagLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 290, 4, [(.read, spaceBase p.connection q,8)]⟩,
   ⟨p.entry + 294, 4, []⟩,
   ⟨p.entry + 298, 4, [(.write, spaceBase p.connection q,8)]⟩]

theorem setFlagScope (e : Loaded load a) (q : Space) :
    Scoped .linuxRV a.b (setFlagLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 290) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, spaceBase a.b.connection q,8) from .inr (.inl (g.flag q))))) ?_
  refine Scoped.cons (g.observed (d := 294) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 298) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, spaceBase a.b.connection q,8) from .inl (g.flag q)))) ?_
  exact Scoped.empty

theorem setFlag (e : Loaded load a) (h : Pending a q 290 (original a) s) :
    ∃ t, Runs a (setFlagLog a.b q) s t ∧ Pending a q 302 (posted a.b (original a) q) t := by
  have c := h.current
  have g := e.geometry
  have area := g.flag q
  have w := c.view.flag g q
  have bank : Saved a (bytes a s) := c.bank
  let value := flagWord a.b (original a) q ||| 8
  have writtenBank := bank.stateStore e area value
  have writtenView := c.view.written_both (spaceBase a.b.connection q) value
  have p111 := c.here
  rw [e.caller] at p111
  have x111 : HasWord s 21 (spaceBase a.b.connection q) := h.saved
  have val111 : mappedBytes (mapping a s) (spaceBase a.b.connection q) 8 = (flagWord a.b (original a) q) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r111,p112⟩ := one_load8 e p111 (by decide) (src := 21) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x111 0 rfl
    (spaceBase a.b.connection q) (BitVec.add_zero _) ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val111] at r111 p112
  have see111 : reg s .x21 = spaceBase a.b.connection q := by
    have val : s.regs.get? .x21 = some (spaceBase a.b.connection q) := x111
    simp [reg,val]
  let u112 := regStep load.actualEntry 290 s 5 (flagWord a.b (original a) q)
  change At (a := a) load u112 294 at p112
  have raw : HasWord u112 5 (flagWord a.b (original a) q) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r112,p113⟩ := one_ori e p112 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ raw 8 rfl
  let u113 := regStep load.actualEntry 294 u112 5 value
  change At (a := a) load u113 298 at p113
  have src : HasWord u113 5 value := word_set (validReg _ (by decide)) _
  have ptr : HasWord u113 21 (spaceBase a.b.connection q) := ((h.saved).regKeep (by decide)).regKeep (by decide)
  have wr : canWrite a.b (spaceBase a.b.connection q) 8 := ⟨by decide,w.align,.inl area⟩
  obtain ⟨r113,p114⟩ := one_store8 e p113 (by decide) (base := 21) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ value _ ptr src 0 rfl (BitVec.add_zero _) wr w.align
  let t := storeStep load.actualEntry 298 u113 (a.physical (spaceBase a.b.connection q)) 8 (value.setWidth 64)
  change At (a := a) load t 302 at p114
  obtain ⟨fr,eq⟩ := store_at e (s := u113) (c.framed.mem p113.frame rfl)
    p114.frame wr (w := value) (off := 298) rfl
  change bytes a t = written (bytes a s) _ _ at eq
  rw [←eq] at writtenBank writtenView
  have seen : reg u113 .x21 = spaceBase a.b.connection q := by
    have eq : u113.regs.get? .x21 = some (spaceBase a.b.connection q) := ptr
    simp [reg,eq]
  have path := r111.append (r112.append r113)
  simp only [observe,e.width,see111,seen,List.cons_append,List.nil_append,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at path
  refine ⟨t,?_,⟨⟨?_,(((c.sp).regKeep (by decide)).regKeep (by decide)).storeKeep,writtenBank,fr⟩,writtenView,
    (((c.state).regKeep (by decide)).regKeep (by decide)).storeKeep,(((c.conn).regKeep (by decide)).regKeep (by decide)).storeKeep⟩,
    (((h.index).regKeep (by decide)).regKeep (by decide)).storeKeep,ptr.storeKeep⟩
  · unfold setFlagLog
    rw [e.entry];exact path
  · rw [e.caller];exact p114

end Quic.OnLossTimer.RISCV64
