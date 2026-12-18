import Proofs.QuicCertExtsInvariant
import Proofs.QuicCertExtsX86ItemChecks

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open EthLib.Serialization

def enterLog (b : Buffers) (os : OS) :=
  (pushLog b ++ beginLog b ++ initLog b os).map Observation.step

theorem enter (e : Loaded load a) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (enterLog a.b os) a.initial t ∧
      Ready a t (prepOffset .wrapper 0) a.b.start 0 ∧ Accumulator os.profile a.b (bytes t.mem) reject := by
  obtain ⟨u,push,p⟩ := push_all e
  obtain ⟨v,start,c⟩ := beginPath e p
  obtain ⟨t,init,r,acc⟩ := initPath e c
  exact ⟨t,.block ((push.append start).append init)
    (((pushScope e).append (beginScope e)).append (initScope e)),r,acc⟩

def toLoopLog (b : Buffers) : List Event := [⟨b.entry + 147,3,[]⟩]

theorem toLoopScope (e : Loaded load a) :
    Scoped os.profile a.b (toLoopLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 147) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem toLoop (e : Loaded load a) {i n tag first last : Nat}
    (c : Ready a s 147 i n) (v : Values s tag first last) :
    ∃ t, Runs a (toLoopLog a.b) s t ∧ Ready a t 150 first n ∧ bytes t.mem = bytes s.mem := by
  have h := c.active
  have p := h.atPC
  let u36 := op4c89c5 s
  have r35 := site35 e p
  have p36 : At a u36 150 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r35
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  exact ⟨u36,run,⟨⟨p36,h.stack,h.bank,h.ambient,h.out⟩,c.base,v.firstWord,c.stop,c.table⟩,rfl⟩

def openLog (b : Buffers) (os : OS) (x : Input) :=
  let start := enterLog b os ++ readLog b os .wrapper b.start x 0
  match next x 0 with
  | none => start
  | some h =>
    let tag := start ++ (wrapperTagLog b).map Observation.step
    if h.tag ≠ 0x30 then tag else
    let stop := tag ++ (wrapperStopLog b).map Observation.step
    if h.stop ≠ x.size then stop else stop ++ (toLoopLog b).map Observation.step

theorem openBound (b : Buffers) (os : OS) (x : Input) :
    cost (openLog b os x) ≤ 90 := by
  have start : cost (enterLog b os) = 16 := by rw [enterLog,cost_steps];rfl
  have read := readBound b os .wrapper b.start x 0
  have tag : (wrapperTagLog b).length = 2 := rfl
  have stop : (wrapperStopLog b).length = 2 := rfl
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

structure Loop (a : Invocation os) (s : Cpu) (base : Nat) (body : Input) (pos : Nat) (st : ScanState) : Prop where
  ready : Ready a s 150 (a.b.start + base + pos) st.seen.length
  scan : Scan os.profile a.b (original a) (bytes s.mem) a.input base body pos st

def Opened (a : Invocation os) (s : Cpu) : Option Der.Header → Prop
  | none => Live a s 864
  | some h => if h.tag = 0x30 ∧ h.stop = a.input.size then
      Loop a s h.start (h.value a.input).content 0 (.initial h.start)
    else Live a s 864

theorem openWrapper (e : Loaded load a) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (openLog a.b os a.input) a.initial t ∧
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

end Quic.CertExts.X86_64
