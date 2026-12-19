import Proofs.QuicOnLossTimerRISCV64ReturnEnd
import Proofs.QuicOnLossTimerDetectorGeometry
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

structure DetectStart (a : Invocation) (q : Space) (s : RAMMachine) : Prop where
  framed : Framed a s
  pc : s.regs.get? .PC = some (a.b.child .detect)
  link : s.regs.get? .x1 = some (a.b.resume .linuxRV 1)
  sp : s.regs.get? .x2 = some (a.b.fp .linuxRV)
  conn : s.regs.get? .x10 = some a.b.state
  arg : s.regs.get? .x11 = some (a.b.work .linuxRV)
  args : DetectArgs .linuxRV a.b q (original a) (bytes a s)
  carried : AcrossScan a.initial s

structure DetectSaved (a : Invocation) (s : RAMMachine) : Prop where
  bank : Saved a (bytes a s)
  state : HasWord s 22 (a.b.state)
  conn : HasWord s 9 (a.b.connection)

def detectSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 80, 4, [(.write, frameBase p + 112,8)]⟩,
   ⟨p.entry + 82, 2, [(.write, frameBase p + 120,8)]⟩,
   ⟨p.entry + 84, 4, []⟩,
   ⟨p.entry + 86, 2, []⟩,
   ⟨p.entry + 88, 4, []⟩]

theorem detectSendScope (e : Loaded load a) :
    Scoped .linuxRV a.b (detectSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 112,8) from .inr (frameStore e 112 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 82) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 120,8) from .inr (frameStore e 120 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 86) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem detectSend (e : Loaded load a) (ready : AcrossScan a.initial s)
    (h : Scan a s 76 3 (some q)) :
    ∃ t, Runs a (detectSendLog a.b) s t ∧ DetectStart a q t ∧ DetectSaved a t := by
  have c := h.ready
  have g := e.geometry
  let x := BitVec.ofNat 64 a.b.conn
  have low := g.work
  have high := g.workNext
  have index := h.lead.chosen q rfl
  have offset : a.b.connection - a.b.state = x := by unfold Buffers.connection x;bv_omega
  have p33 := c.here
  rw [e.caller] at p33
  obtain ⟨r33,p34⟩ := one_sub e p33 (by decide) (lhs := 9) (rhs := 22) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ c.conn c.state rfl
  rw [offset] at r33 p34
  let u34 := regStep load.actualEntry 76 s 5 x
  change At (a := a) load u34 80 at p34
  have sp : HasWord u34 2 (frameBase a.b) := c.sp.regKeep (by decide)
  have val : HasWord u34 5 x := word_set (validReg _ (by decide)) _
  have wr : canWrite a.b (a.b.work .linuxRV) 8 := ⟨by decide,low.aligned,.inr low.write⟩
  obtain ⟨r34,p35⟩ := one_store8 e p34 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ x _ sp val 112 rfl (workAddr a.b).symm wr low.aligned
  let u35 := storeStep load.actualEntry 80 u34 (a.physical (a.b.work .linuxRV)) 8 (x.setWidth 64)
  change At (a := a) load u35 82 at p35
  obtain ⟨f0,b0⟩ := store_at e (s := u34) (c.framed.mem p34.frame rfl)
    p35.frame wr (w := x) (off := 80) rfl
  change bytes a u35 = written (bytes a s) _ _ at b0
  have idx : HasWord u35 20 q.id := (index.regKeep (by decide)).storeKeep
  have sp1 : HasWord u35 2 (frameBase a.b) := sp.storeKeep
  have wr1 : canWrite a.b (a.b.work .linuxRV + 8) 8 := ⟨by decide,high.aligned,.inr high.write⟩
  obtain ⟨r35,p36⟩ := one_store8 e p35 (by decide) (base := 2) (src := 20)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ q.id _ sp1 idx 120 rfl (nextAddr a.b).symm wr1 high.aligned
  let u36 := storeStep load.actualEntry 82 u35 (a.physical (a.b.work .linuxRV + 8)) 8 (q.id.setWidth 64)
  change At (a := a) load u36 84 at p36
  obtain ⟨fr,b1⟩ := store_at e (s := u35) f0 p36.frame wr1 (w := q.id) (off := 82) rfl
  change bytes a u36 = written (bytes a u35) _ _ at b1
  rw [b0] at b1
  have bank := (Saved.store c.bank e (localWork e) x).store e (localNext e) q.id
  have view := (c.view.stack g low.read x).stack g high.read q.id
  rw [←b1] at bank view
  have rhs36 : HasWord u36 22 (a.b.state) := (c.state.regKeep (by decide)).storeKeep.storeKeep
  obtain ⟨r36,p37⟩ := one_add e p36 (by decide) (lhs := 0) (rhs := 22) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs36 rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r36 p37
  let u37 := regStep load.actualEntry 84 u36 10 (a.b.state)
  change At (a := a) load u37 86 at p37
  have lhs37 : HasWord u37 2 (frameBase a.b) := (sp1.storeKeep).regKeep (by decide)
  obtain ⟨r37,p38⟩ := one_addi e p37 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs37 112 rfl
  let u38 := regStep load.actualEntry 86 u37 11 (frameBase a.b + 112)
  change At (a := a) load u38 88 at p38
  have aligned : (a.b.child .detect).toNat % 4 = 0 := by
    have eq : (callSite .linuxRV 1).kind = .detect := rfl
    rw [← eq,e.located.child,(a.calls 1).entryIdentity,(e.link 1).1,
      (a.calls 1).elfFixed (.inr (.inr rfl))]
    rfl
  let t := callStep load.actualEntry 88 (a.b.child .detect) u38
  obtain ⟨r38,dest,frame,link⟩ := one_call e p38 (by decide) rfl (-1176) rfl _ (target1 e) aligned
  have run := r33.append (r34.append (r35.append (r36.append (r37.append (r38)))))
  simp only [observe,e.width,reg2 sp,reg2 sp1,List.cons_append,List.nil_append] at run
  have apart : (a.b.work .linuxRV).toNat + 8 ≤ (a.b.work .linuxRV + 8).toNat := by
    rw [g.work_nat,g.next_nat];omega
  refine ⟨t,?_,⟨fr.mem frame rfl,dest,link,?_,?_,?_,⟨view,?_,?_⟩,ready.chain (scan_keeps run)⟩,⟨bank,?_,?_⟩⟩
  · unfold detectSendLog
    rw [e.entry];exact run
  · exact (((sp1.storeKeep).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · rw [workAddr];exact (word_set (n := 11) (validReg _ (by decide)) _).callKeep (by decide)
  · change wordAt (bytes a u36) _ = _
    rw [b1,wordPreserved _ _ _ _ (.inr apart),wordWritten]
  · change wordAt (bytes a u36) _ = _
    rw [b1,wordWritten]
  · exact ((((c.state.regKeep (by decide)).storeKeep.storeKeep).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((c.conn.regKeep (by decide)).storeKeep.storeKeep).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)

end Quic.OnLossTimer.RISCV64
