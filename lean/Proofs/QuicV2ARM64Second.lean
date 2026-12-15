import Proofs.QuicV2ARM64Prepare

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes width)
open Quic.Vget.ARM64 (OS Fetched Entry expectedTrace)
open Registered (Public)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Call os} {s t : State} {v : Nat}

theorem Prepared.entry (d : Prepared a s t) : SecondLeafEntry a.l.actualEntry t := by
  have size := d.size
  have bound := a.clipBound
  have cnt := (offset96 (frameBase a.s)).1
  have out := (offset96 (frameBase a.s)).2
  refine ⟨⟨d.pc,d.run,d.work.body⟩,d.work.decoder,a.entry.leafCode,by rw [d.stack];exact a.entry.frameAligned,
    a.alignedLink,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [d.addr]
    obtain ⟨align,valid⟩ := a.staging
    refine ⟨align,?_⟩
    unfold Baseline.Region.Valid at valid ⊢
    dsimp only at valid ⊢
    omega
  · rw [d.addr,cnt];exact a.count
  · rw [d.addr,out];exact a.entry.scratch
  · rw [d.addr,out]
    have far := subApart (off := 112) (len := 16) a.entry.frameCode (by decide)
    exact fun i hi j hj => Ne.symm (far j hj i hi)
  · rw [d.addr]
    rw [out]
    exact gap _ 112 96 16 _ (by decide) (by omega) (by omega)
  · rw [d.addr,cnt,out]
    exact gap _ 112 104 16 8 (by decide) (by decide) (by decide)
  · rw [d.addr,cnt]
    exact d.work.read (a.read 104 (by decide))
  · rw [d.addr]
    intro i hi
    exact d.work.read (a.copyRead i (by omega))
  · rw [d.addr,out]
    exact d.work.write a.entry.writeWidth
  · rw [d.addr,out,plus8]
    exact d.work.write a.entry.writeValue

def tailBytes (a : Call os) := (a.bytes.drop a.key.first).take 8

theorem Prepared.bytes (d : Prepared a s t) :
    wireBytes (stagedCount t) t.mem.read8 (stagedPointer t) = tailBytes a := by
  refine Decode.staged_bytes d.size ?_
  intro j hj
  rw [d.size] at hj
  rw [d.copy j hj,cursorCell]
  rfl

theorem Prepared.widthEq (d : Prepared a s t) (more : a.key.first < a.key.extent.toNat) :
    width (stagedCount t) t.mem.read8 (stagedPointer t) = a.key.second := by
  have positive : 0 < clipped a.key := by unfold clipped;omega
  have nz : stagedCount t ≠ 0#64 := by
    intro hz
    have h := d.size
    rw [hz,BitVec.toNat_zero] at h
    omega
  have same := d.copy 0 positive
  simp only [relativeAddress,BitVec.add_zero] at same
  have eq : a.key.second = 2 ^ ((a.s.mem.read8 (cursor a.key)).toNat / 64) := by
    change (if a.key.first < a.key.extent.toNat then 2 ^ ((a.s.mem.read8 (cursor a.key)).toNat / 64)
      else 0) = _
    rw [if_pos more]
  unfold width
  rw [if_neg (show stagedCount t ≠ 0 from nz),same,eq]

structure Second (a : Call os) (v : Nat) (s u : State) : Prop where
  route : Route a.l.actualEntry s (preparePlan a.key) [a.l.actualEntry+144] u
  stable : platform u = platform a.s
  pc : u.pc = a.l.actualEntry+144
  run : u.status = .Running
  stack : u.sp = frameBase a.s
  r19 : u.readReg64 (.gpr 19) = entryWire a.s
  r21 : u.readReg64 (.gpr 21) = entryOut a.s
  r22 : u.readReg64 (.gpr 22) = BitVec.ofNat 64 v
  effect : ∃ m, Work a.s m ∧ m.read64 (frameBase a.s + 128) = cursor a.key ∧
    PairRead m (frameBase a.s) (tailBytes a) u

theorem second (e : Ready a v s) : ∃ u, Second a v s u := by
  obtain ⟨t,d⟩ := prepare e
  obtain ⟨q,u,stable,entered,pre,trace,qm,link,input,ptr,dst,_,pc,live,stack,status,mem,regs⟩ :=
    second_leaf_fetched _ _ d.entry
  refine ⟨u,?_,stable.trans (d.stable.trans e.stable),pc,live,stack.trans d.stack,
    (regs 19 (by decide) (by decide)).trans (d.r19.trans e.r19),
    (regs 21 (by decide) (by decide)).trans (d.r21.trans e.r21),
    (regs 22 (by decide) (by decide)).trans (d.r22.trans e.r22),
    t.mem,d.work,d.saved,?_⟩
  · have path := (d.route.append (.scalar pre)).append (.invoke entered trace (pc.trans link.symm))
    have count : Quic.Vget.ARM64.available q = stagedCount t := by
      rw [Quic.Vget.ARM64.available,qm,ptr];rfl
    have chosen : Quic.Vget.ARM64.selectedWidth q = a.key.second := by
      rw [Quic.Vget.ARM64.selectedWidth,count,qm,input]
      exact d.widthEq e.more
    have n : stagedCount t = BitVec.ofNat 64 (clipped a.key) := by
      simp [← d.size]
    change Route _ _ (_ ++ leafTrace _ (Quic.Vget.ARM64.input q) (Quic.Vget.ARM64.availablePtr q)
      (Quic.Vget.ARM64.output q) (Quic.Vget.ARM64.available q) (Quic.Vget.ARM64.selectedWidth q)) _ _ at path
    rw [link,chosen,count,n,input,ptr,dst,d.addr,(offset96 _).1,(offset96 _).2] at path
    unfold preparePlan
    rw [a.leaf]
    exact path
  · have x : stagedPointer t + 16 = frameBase a.s + 112 := by rw [d.addr,(offset96 _).2]
    rw [x] at mem
    exact pairRead d.bytes status mem

end Quic.V2.ARM64
