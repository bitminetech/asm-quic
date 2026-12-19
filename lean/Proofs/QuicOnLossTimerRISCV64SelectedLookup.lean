import Proofs.QuicOnLossTimerRISCV64Found
import Proofs.QuicOnLossTimerRISCV64SelectedSend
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

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def selectedRecvLog (p : Buffers) : List Event :=
  [⟨p.entry + 284, 4, [(.read, frameBase p + 136,8)]⟩,
   ⟨p.entry + 286, 2, []⟩]

theorem selectedRecvScope (e : Loaded load a) :
    Scoped .linuxRV a.b (selectedRecvLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 284) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 136,8) from .inr (.inr (Geometry.inStack (frameStore e 136 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 286) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem selectedRecv {u : RAMMachine} (e : Loaded load a)
    (h : SpaceBack a .selected x u s) :
    ∃ t, Runs a (selectedRecvLog a.b) s t ∧ Found a x 288 u t := by
  have c := h.ready
  have out := e.geometry.pnOutput
  have pc := c.here
  rw [e.caller] at pc
  have p108 : At (a := a) load s 284 := pc
  have result : mappedBytes (mapping a s) (a.b.pnOutput .linuxRV) 8 = Space.Registered.result x :=
    (mappedWord out.fit rfl).trans h.result
  obtain ⟨r108,p109⟩ := one_load8 e p108 (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 136 rfl
    _ (pnOutputAddr a.b).symm ⟨by decide,out.aligned,.inr (.inr out.read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [result] at r108 p109
  let u109 := regStep load.actualEntry 284 s 10 (Space.Registered.result x)
  change At (a := a) load u109 286 at p109
  have lhs109 : HasWord u109 10 (Space.Registered.result x) := word_set (n := 10) (validReg _ (by decide)) _
  have rhs109 : HasWord u109 9 (a.b.connection) := (c.conn).regKeep (by decide)
  obtain ⟨r109,p110⟩ := one_add e p109 (by decide) (lhs := 10) (rhs := 9) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs109 rhs109 rfl
  let u110 := regStep load.actualEntry 286 u109 10 (Space.Registered.result x + a.b.connection)
  change At (a := a) load u110 288 at p110
  have run := r108.append r109
  simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at run
  refine ⟨u110,?_,⟨⟨⟨?_,((c.sp).regKeep (by decide)).regKeep (by decide),c.bank,c.framed.mem p110.frame rfl⟩,
    c.view,((c.state).regKeep (by decide)).regKeep (by decide),((c.conn).regKeep (by decide)).regKeep (by decide)⟩,?_,?_⟩⟩
  · unfold selectedRecvLog
    rw [e.entry];exact run
  · rw [e.caller];exact p110
  · exact (h.keeps.regKeep (dst := 10) (off := 284) (base := load.actualEntry)
      (v := Space.Registered.result x) (by decide) (by decide) (by decide) (by decide)).regKeep
      (by decide) (by decide) (by decide) (by decide)
  · unfold addressOf;rw [BitVec.add_comm]
    exact word_set (n := 10) (validReg _ (by decide)) _

theorem selectedLookup (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 272) (value : HasWord s 20 (x)) (valid : Space.Registered.validIndex x) :
    ∃ t, ViaLookup a .selected (selectedSendLog a.b) (selectedRecvLog a.b) s t ∧
      Found a x 288 s t := by
  obtain ⟨u,ru,d⟩ := selectedSend e z c value valid
  obtain ⟨v,rv,back,len,foot⟩ := d.child.invoke e z d.anchor
  obtain ⟨t,rt,found⟩ := selectedRecv e back
  exact ⟨t,⟨selectedSendScope e,selectedRecvScope e,u,v,ru,d.current,rv,len,foot,rt⟩,
    found.ready,d.keeps.trans found.keeps,found.value⟩

end Quic.OnLossTimer.RISCV64
