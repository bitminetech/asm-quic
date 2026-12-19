import Proofs.QuicOnLossTimerRISCV64UnackedBack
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

def unackedSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 308, 4, []⟩,
   ⟨p.entry + 312, 4, [(.write, frameBase p + 112,8)]⟩,
   ⟨p.entry + 314, 2, [(.write, frameBase p + 120,8)]⟩,
   ⟨p.entry + 316, 4, []⟩,
   ⟨p.entry + 318, 2, []⟩,
   ⟨p.entry + 320, 4, []⟩,
   ⟨p.entry + 322, 4, []⟩]

theorem unackedSendScope (e : Loaded load a) :
    Scoped .linuxRV a.b (unackedSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 308) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 312) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 112,8) from .inr (frameStore e 112 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 314) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 120,8) from .inr (frameStore e 120 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 316) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 318) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 320) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 322) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unackedSend (e : Loaded load a) (z : UnackedEnv a)
    (h : Pending a q 308 (posted a.b (original a) q) s) :
    ∃ t, Runs a (unackedSendLog a.b) s t ∧ UnackedStart a q t ∧ UnackedSaved a q t := by
  have c := h.current
  have g := e.geometry
  let x := BitVec.ofNat 64 a.b.conn
  have low := g.work
  have high := g.workNext
  have index := h.index
  have offset : a.b.connection - a.b.state = x := by unfold Buffers.connection x;bv_omega
  have p116 := c.here
  rw [e.caller] at p116
  obtain ⟨r116,p117⟩ := one_sub e p116 (by decide) (lhs := 9) (rhs := 22) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ c.conn c.state rfl
  rw [offset] at r116 p117
  let u117 := regStep load.actualEntry 308 s 5 x
  change At (a := a) load u117 312 at p117
  have sp : HasWord u117 2 (frameBase a.b) := c.sp.regKeep (by decide)
  have val : HasWord u117 5 x := word_set (validReg _ (by decide)) _
  have wr : canWrite a.b (a.b.work .linuxRV) 8 := ⟨by decide,low.aligned,.inr low.write⟩
  obtain ⟨r117,p118⟩ := one_store8 e p117 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ x _ sp val 112 rfl (workAddr a.b).symm wr low.aligned
  let u118 := storeStep load.actualEntry 312 u117 (a.physical (a.b.work .linuxRV)) 8 (x.setWidth 64)
  change At (a := a) load u118 314 at p118
  obtain ⟨f0,b0⟩ := store_at e (s := u117) (c.framed.mem p117.frame rfl)
    p118.frame wr (w := x) (off := 312) rfl
  change bytes a u118 = written (bytes a s) _ _ at b0
  have idx : HasWord u118 20 q.id := (index.regKeep (by decide)).storeKeep
  have sp1 : HasWord u118 2 (frameBase a.b) := sp.storeKeep
  have wr1 : canWrite a.b (a.b.work .linuxRV + 8) 8 := ⟨by decide,high.aligned,.inr high.write⟩
  obtain ⟨r118,p119⟩ := one_store8 e p118 (by decide) (base := 2) (src := 20)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ q.id _ sp1 idx 120 rfl (nextAddr a.b).symm wr1 high.aligned
  let u119 := storeStep load.actualEntry 314 u118 (a.physical (a.b.work .linuxRV + 8)) 8 (q.id.setWidth 64)
  change At (a := a) load u119 316 at p119
  obtain ⟨fr,b1⟩ := store_at e (s := u118) f0 p119.frame wr1 (w := q.id) (off := 314) rfl
  change bytes a u119 = written (bytes a u118) _ _ at b1
  rw [b0] at b1
  have bank := (Saved.store c.bank e (localWork e) x).store e (localNext e) q.id
  have view := (c.view.stack g low.read x).stack g high.read q.id
  rw [←b1] at bank view
  have rhs119 : HasWord u119 22 (a.b.state) := (c.state.regKeep (by decide)).storeKeep.storeKeep
  obtain ⟨r119,p120⟩ := one_add e p119 (by decide) (lhs := 0) (rhs := 22) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs119 rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r119 p120
  let u120 := regStep load.actualEntry 316 u119 10 (a.b.state)
  change At (a := a) load u120 318 at p120
  have lhs120 : HasWord u120 2 (frameBase a.b) := (sp1.storeKeep).regKeep (by decide)
  obtain ⟨r120,p121⟩ := one_addi e p120 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs120 112 rfl
  let u121 := regStep load.actualEntry 318 u120 11 (frameBase a.b + 112)
  change At (a := a) load u121 320 at p121
  have lhs121 : HasWord u121 2 (frameBase a.b) := ((sp1.storeKeep).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r121,p122⟩ := one_addi e p121 (by decide) (src := 2) (dst := 12) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs121 128 rfl
  let u122 := regStep load.actualEntry 320 u121 12 (frameBase a.b + 128)
  change At (a := a) load u122 322 at p122
  let t := callStep load.actualEntry 322 (a.b.child .unacked) u122
  obtain ⟨r122,dest,frame,link⟩ := one_call e p122 (by decide) rfl 78 rfl _ (target8 e) z.aligned
  have run := r116.append (r117.append (r118.append (r119.append (r120.append (r121.append (r122))))))
  simp only [observe,e.width,reg2 sp,reg2 sp1,List.cons_append,List.nil_append] at run
  have apart : (a.b.work .linuxRV).toNat + 8 ≤ (a.b.work .linuxRV + 8).toNat := by
    rw [g.work_nat,g.next_nat];omega
  refine ⟨t,?_,⟨fr.mem frame rfl,dest,link,?_,?_,?_,?_,?_,?_,view⟩,⟨bank,?_,?_,?_,?_⟩⟩
  · unfold unackedSendLog
    rw [e.entry];exact run
  · exact ((((sp1.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · rw [workAddr];exact ((word_set (n := 11) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · change HasWord t 12 (a.b.pnInput .linuxRV)
    rw [pnInputAddr];exact (word_set (n := 12) (validReg _ (by decide)) _).callKeep (by decide)
  · change wordAt (bytes a u119) _ = _
    rw [b1,wordPreserved _ _ _ _ (.inr apart),wordWritten]
  · change wordAt (bytes a u119) _ = _
    rw [b1,wordWritten]
  · exact (((((c.state.regKeep (by decide)).storeKeep.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((((c.conn.regKeep (by decide)).storeKeep.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((((index.regKeep (by decide)).storeKeep.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((((h.saved.regKeep (by decide)).storeKeep.storeKeep).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)

end Quic.OnLossTimer.RISCV64
