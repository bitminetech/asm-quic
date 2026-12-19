import Proofs.QuicOnLossTimerRISCV64Found
import Proofs.QuicOnLossTimerRISCV64LossSend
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

def lossRecvLog (p : Buffers) : List Event :=
  [⟨p.entry + 46, 2, [(.read, frameBase p + 136,8)]⟩,
   ⟨p.entry + 48, 4, []⟩]

theorem lossRecvScope (e : Loaded load a) :
    Scoped .linuxRV a.b (lossRecvLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 46) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 136,8) from .inr (.inr (Geometry.inStack (frameStore e 136 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossRecv {u : RAMMachine} (e : Loaded load a)
    (h : SpaceBack a .loss x u s) :
    ∃ t, Runs a (lossRecvLog a.b) s t ∧ Found a x 50 u t := by
  have c := h.ready
  have out := e.geometry.pnOutput
  have pc := c.here
  rw [e.caller] at pc
  have p22 : At (a := a) load s 46 := pc
  have result : mappedBytes (mapping a s) (a.b.pnOutput .linuxRV) 8 = Space.Registered.result x :=
    (mappedWord out.fit rfl).trans h.result
  obtain ⟨r22,p23⟩ := one_load8 e p22 (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 136 rfl
    _ (pnOutputAddr a.b).symm ⟨by decide,out.aligned,.inr (.inr out.read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [result] at r22 p23
  let u23 := regStep load.actualEntry 46 s 10 (Space.Registered.result x)
  change At (a := a) load u23 48 at p23
  have lhs23 : HasWord u23 10 (Space.Registered.result x) := word_set (n := 10) (validReg _ (by decide)) _
  have rhs23 : HasWord u23 9 (a.b.connection) := (c.conn).regKeep (by decide)
  obtain ⟨r23,p24⟩ := one_add e p23 (by decide) (lhs := 10) (rhs := 9) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs23 rhs23 rfl
  let u24 := regStep load.actualEntry 48 u23 10 (Space.Registered.result x + a.b.connection)
  change At (a := a) load u24 50 at p24
  have run := r22.append r23
  simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at run
  refine ⟨u24,?_,⟨⟨⟨?_,((c.sp).regKeep (by decide)).regKeep (by decide),c.bank,c.framed.mem p24.frame rfl⟩,
    c.view,((c.state).regKeep (by decide)).regKeep (by decide),((c.conn).regKeep (by decide)).regKeep (by decide)⟩,?_,?_⟩⟩
  · unfold lossRecvLog
    rw [e.entry];exact run
  · rw [e.caller];exact p24
  · exact (h.keeps.regKeep (dst := 10) (off := 46) (base := load.actualEntry)
      (v := Space.Registered.result x) (by decide) (by decide) (by decide) (by decide)).regKeep
      (by decide) (by decide) (by decide) (by decide)
  · unfold addressOf;rw [BitVec.add_comm]
    exact word_set (n := 10) (validReg _ (by decide)) _

def AcrossScan (s t : RAMMachine) :=
  ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 →
    (s.regs.get? r).isSome → (t.regs.get? r).isSome

theorem AcrossScan.chain {u} (x : AcrossScan s t) (y : AcrossScan t u) : AcrossScan s u :=
  fun r p n k h => y r p n k (x r p n k h)

theorem scan_keeps {es} (run : Runs a es s t) : AcrossScan s t :=
  fun r _ _ _ => run.known r

theorem lossLookup (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 34) (value : HasWord s 18 (x)) (valid : Space.Registered.validIndex x) :
    ∃ t, ViaLookup a .loss (lossSendLog a.b) (lossRecvLog a.b) s t ∧
      Found a x 50 s t ∧ AcrossScan s t := by
  obtain ⟨u,ru,d⟩ := lossSend e z c value valid
  obtain ⟨es,v,rv,ev,trace,len,foot⟩ := d.child.evidence e z
  subst es
  have back := ev.back e d.child d.anchor
  have through : AcrossScan u v := by
    intro r pc next different before
    by_cases eq : r = .x12
    · subst r;exact ev.scratch12
    rw [ev.keeps r pc next different eq]
    exact before
  obtain ⟨t,rt,found⟩ := lossRecv e back
  exact ⟨t,⟨lossSendScope e,lossRecvScope e,u,v,ru,d.current,rv,len,foot,rt⟩,
    ⟨found.ready,d.keeps.trans found.keeps,found.value⟩,(scan_keeps ru).chain (through.chain (scan_keeps rt))⟩

end Quic.OnLossTimer.RISCV64
