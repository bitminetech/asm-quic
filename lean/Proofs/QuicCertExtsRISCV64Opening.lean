import Proofs.QuicCertExtsInvariant
import Proofs.QuicCertExtsRISCV64ItemChecks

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

def enterLog (b : Buffers) :=
  (pushLog b ++ beginLog b ++ initLog b).map Observation.step

theorem enter (e : Loaded load a) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (enterLog a.b) a.initial t ∧
      Ready a t (prepOffset .wrapper 0) a.b.start 0 ∧ Accumulator .linuxRV a.b (bytes a t) reject := by
  obtain ⟨u,push,p⟩ := push_all e
  obtain ⟨v,start,c⟩ := beginPath e p
  obtain ⟨t,init,r,acc⟩ := initPath e c
  exact ⟨t,.block ((push.append start).append init)
    (((pushScope e).append (beginScope e)).append (initScope e)),r,acc⟩

def toLoopLog (b : Buffers) : List Event := [⟨b.entry + 98,2,[]⟩]

theorem toLoopScope (e : Loaded load a) :
    Scoped .linuxRV a.b (toLoopLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 98) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem toLoop (e : Loaded load a) {i n tag first last : Nat}
    (c : Ready a s 98 i n) (v : Values s tag first last) :
    ∃ t, Runs a (toLoopLog a.b) s t ∧ Ready a t 100 first n ∧ bytes a t = bytes a s := by
  have h := c.active
  have p : At (a := a) load s 98 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨run,f⟩ := one_add e p (by decide) (lhs := 0) (rhs := 14) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl v.firstWord rfl
  rw [BitVec.zero_add] at run f
  let t := regStep load.actualEntry 98 s 18 (BitVec.ofNat 64 first)
  refine ⟨t,?_,⟨⟨?_,h.frame.mem f.frame rfl,h.stack.regKeep (by decide),h.bank,h.out.regKeep (by decide)⟩,
    c.base.regKeep (by decide),word_set (validReg _ (by decide)) _,c.stop.regKeep (by decide),
    c.table.regKeep (by decide)⟩,rfl⟩
  · simp only [observe,e.width] at run
    unfold toLoopLog
    rw [e.link.current];exact run
  · rw [e.link.current];exact f.pc

def openLog (b : Buffers) (x : Input) :=
  let start := enterLog b ++ readLog b .wrapper b.start x 0
  match next x 0 with
  | none => start
  | some h =>
    let tag := start ++ (wrapperTagLog b).map Observation.step
    if h.tag ≠ 0x30 then tag else
    let stop := tag ++ (wrapperStopLog b).map Observation.step
    if h.stop ≠ x.size then stop else stop ++ (toLoopLog b).map Observation.step

theorem openBound (b : Buffers) (x : Input) :
    cost (openLog b x) ≤ 90 := by
  have start : cost (enterLog b) = 23 := by rw [enterLog,cost_steps];rfl
  have read := readBound b .wrapper b.start x 0
  have tag : (wrapperTagLog b).length = 2 := rfl
  have stop : (wrapperStopLog b).length = 1 := rfl
  have last : (toLoopLog b).length = 1 := rfl
  unfold openLog
  dsimp only
  split
  · rw [cost_append];omega
  · split
    · rw [cost_append,cost_steps,cost_append];omega
    · split
      · rw [cost_append,cost_steps,cost_append,cost_steps,cost_append];omega
      · rw [cost_append,cost_steps,cost_append,cost_steps,cost_append,cost_steps,cost_append];omega

structure Loop (a : Invocation) (s : RAMMachine) (base : Nat) (body : Input) (pos : Nat) (st : ScanState) : Prop where
  ready : Ready a s 100 (a.b.start + base + pos) st.seen.length
  scan : Scan .linuxRV a.b (original a) (bytes a s) a.input base body pos st

def Opened (a : Invocation) (s : RAMMachine) : Option Der.Header → Prop
  | none => Live a s 562
  | some h => if h.tag = 0x30 ∧ h.stop = a.input.size then
      Loop a s h.start (h.value a.input).content 0 (.initial h.start)
    else Live a s 562

theorem openWrapper (e : Loaded load a) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (openLog a.b a.input) a.initial t ∧
      Opened a t (next a.input 0) := by
  obtain ⟨u,start,r,acc⟩ := enter e
  obtain ⟨v,read,parsed⟩ := readNext e .wrapper e.source.borrow (Nat.zero_le _) r r.stop
  have pre := start.append read
  unfold openLog
  dsimp only
  cases header : next a.input 0 with
  | none =>
    rw [header] at parsed
    exact ⟨v,pre,parsed⟩
  | some z =>
    dsimp only
    rw [header,ReadResult] at parsed
    obtain ⟨y,path,ready,_,mem,fields⟩ := wrapperTag e parsed.ready parsed.fields
      (z.tag ≠ 0x30) (tagNe _ 0x30)
    have tag := pre.append (.block path (wrapperTagScope e))
    by_cases bad : z.tag ≠ 0x30
    · rw [if_pos bad] at ready ⊢
      exact ⟨y,tag,by rw [Opened,if_neg (fun h => bad h.1)];exact ready.active⟩
    rw [if_neg bad] at ready ⊢
    have stopBound := (next_bounds e.source.limit header).2.2.2
    obtain ⟨w,path',ready',_,mem',fields'⟩ := wrapperStop e ready fields
      (z.stop ≠ a.input.size) (endNe e.source stopBound)
    have stop := tag.append (.block path' (wrapperStopScope e))
    by_cases short : z.stop ≠ a.input.size
    · rw [if_pos short] at ready' ⊢
      exact ⟨w,stop,by rw [Opened,if_neg (fun h => short h.2)];exact ready'.active⟩
    rw [if_neg short] at ready' ⊢
    have same := Classical.byContradiction short
    obtain ⟨t,step,atLoop,eq⟩ := toLoop e ready' fields'
    refine ⟨t,.append stop (.block step (toLoopScope e)),?_⟩
    rw [Opened,if_pos (And.intro (Classical.byContradiction bad) same)]
    refine ⟨atLoop,?_⟩
    rw [eq,mem',mem]
    exact startScan e.source header same (acc.work e.geometry parsed.delta.area)

end Quic.CertExts.RISCV64
