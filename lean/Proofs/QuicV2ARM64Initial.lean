import Proofs.QuicV2ARM64Guard
import Proofs.QuicV2ARM64Work
import Proofs.QuicV2Baseline

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes width)
open Quic.Vget.ARM64 (OS Fetched Entry expectedTrace)
open Registered (Public)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Call os} {s t u : State}

structure Final (a : Call os) (t : State) : Prop where
  back : t.pc = Linked.resume a.l
  abi : ABI a.s t
  perm : t.mem.perm = a.s.mem.perm
  read : ∀ p n, a.s.mem.canRead p n = true → t.mem.canRead p n = true
  observed : match result a.bytes with
    | .error c => c = 2 ∧ t.readReg64 (.gpr 0) = 2 ∧ Local a.s t.mem
    | .ok v => t.readReg64 (.gpr 0) = 0 ∧ Published a.s t v

theorem restore (a : Call os) (w : Work a.s s.mem) (stack : s.sp = frameBase a.s)
    (stable : platform t = platform a.s)
    (pc : t.pc = s.mem.read64 (s.sp+8)) (run : t.status = .Running)
    (sp : t.sp = s.sp + 144)
    (regs : ∀ r off, (r,off) ∈ savedRegisters → t.readReg64 (.gpr r) = s.mem.read64 (s.sp+off)) :
    t.pc = Linked.resume a.l ∧ ABI a.s t := by
  refine ⟨?_,run,stable,?_,?_⟩
  · rw [pc,stack,w.saved (r := 30) (by decide)]
    exact a.lr
  · rw [sp,stack,frameBase,BitVec.sub_add_cancel]
  · intro r off here
    rw [regs _ _ here,stack,w.saved here]

theorem rejected (a : Call os) (w : Work a.s s.mem) (stack : s.sp = frameBase a.s)
    (stable : platform t = platform a.s) (ret : Returned s t 2) (bad : result a.bytes = .error 2) :
    Final a t := by
  obtain ⟨pc,run,mem,sp,status,saved⟩ := ret
  obtain ⟨back,abi⟩ := restore a w stack stable pc run sp saved
  refine ⟨back,abi,by rw [mem];exact w.perm,?_,?_⟩
  · rw [mem];exact fun _ _ h => w.read h
  rw [bad]
  exact ⟨rfl,status,mem.symm ▸ w.localMem⟩

theorem witness (a : Call os) (path : Route a.l.actualEntry a.s (plan a.key) (links a.key) t)
    (done : Final a t) : Registered.Witness (model os) a t (plan a.key) := by
  have safe := a.guard
  refine ⟨⟨path.untilReturn safe.1,done.back⟩,path,rfl,?_,a.owned,done.abi,?_⟩
  · have limit : Registered.limit os.profile = 240 := by cases os <;> rfl
    rw [limit]
    exact safe.2
  · have evidence := done.observed
    simp only [Registered.Matches,model]
    cases e : result a.bytes <;> rw [e] at evidence <;> simp only [e,Option.some.injEq] <;> exact evidence

def PairRead (m : Memory) (fp : Word) (bytes : List UInt8) (t : State) :=
  t.readReg64 (.gpr 0) = (match Quic.Vget.reference bytes with
    | .error code => code.toBitVec
    | .ok _ => (0 : Word)) ∧
  t.mem = (match Quic.Vget.reference bytes with
    | .error _ => m
    | .ok (k,v,_) => storePair m fp (BitVec.ofNat 64 k) (BitVec.ofNat 64 v))

theorem pairRead {n p fp : Word} {m : Memory} {bs}
    (same : wireBytes n m.read8 p = bs)
    (status : t.readReg64 (.gpr 0) = Quic.Vget.statusWord n m.read8 p)
    (memory : t.mem = Quic.Vget.writeReference n m.read8 p m (fun k v =>
      (m.write64 (fp+112) k).write64 (relativeAddress (fp+112) 8) v)) :
    PairRead m fp bs t := by
  subst bs
  unfold PairRead
  unfold Quic.Vget.statusWord at status
  unfold Quic.Vget.writeReference at memory
  rw [plus8] at memory
  cases h : Quic.Vget.reference (wireBytes n m.read8 p) <;> rw [h] at status memory <;>
    exact ⟨status,memory⟩

structure Initial (a : Call os) (t : State) : Prop where
  route : Route a.l.actualEntry a.s (initialPlan a.key) [a.l.actualEntry + 52] t
  stable : platform t = platform a.s
  pc : t.pc = a.l.actualEntry + 52
  running : t.status = .Running
  stack : t.sp = frameBase a.s
  read : PairRead (frameMemory a.s) (frameBase a.s) a.bytes t
  wire : t.readReg64 (.gpr 19) = entryWire a.s
  endPtr : t.readReg64 (.gpr 20) = entryWire a.s + wireExtent a.s
  out : t.readReg64 (.gpr 21) = entryOut a.s

theorem initial (a : Call os) : ∃ t, Initial a t := by
  obtain ⟨p,stable,prologue,spEq,mem,wire,count,out,n,leaf⟩ := start_frame _ _ a.entry
  obtain ⟨q,t,kept,entered,pre,trace,qm,link,input,ptr,dst,_,pc,run,stack,status,wr,r19,r20,r21⟩ :=
    first_leaf_fetched _ _ leaf
  have eq : wireBytes (wireExtent a.s) (frameMemory a.s).read8 (entryWire a.s) = a.bytes := by
    apply Decode.bytes_eq rfl
    intro i hi
    simp only [Memory.read8,frameSpan _ _ _ a.entry.frameWire i hi]
  have selected := Decode.same_width eq
  rw [wire,n,mem,spEq] at wr
  rw [wire,n,mem] at status
  refine ⟨t,?_,kept.trans stable,pc,run,stack.trans spEq,pairRead eq status wr,r19.trans wire,
    by rw [r20,wire,n],r21.trans out⟩
  have path := ((Route.body prologue).append (.scalar pre)).append
    (.invoke entered trace (pc.trans link.symm))
  have widthEq : Quic.Vget.ARM64.selectedWidth q = a.key.first := by
    rw [Quic.Vget.ARM64.selectedWidth,Quic.Vget.ARM64.available,qm,input,ptr,n,wire,mem]
    exact selected
  have leafEq : expectedTrace (a.l.actualEntry-57008) q =
      leafTrace a.key.leaf a.key.wire a.key.count (sp a.key+112) a.key.extent a.key.first := by
    change leafTrace _ (Quic.Vget.ARM64.input q) (Quic.Vget.ARM64.availablePtr q)
      (Quic.Vget.ARM64.output q) (Quic.Vget.ARM64.available q) (Quic.Vget.ARM64.selectedWidth q) = _
    rw [widthEq,Quic.Vget.ARM64.available,qm,ptr,n,dst,input,wire,count,spEq,a.leaf]
    rfl
  have setup : firstCallTrace a.l.actualEntry p = setupTrace a.l.actualEntry (entryCount a.s) := by
    simp only [firstCallTrace,setupTrace,count]
  rw [setup,leafEq,link] at path
  exact path

end Quic.V2.ARM64
