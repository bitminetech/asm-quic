import Proofs.QuicDetectLossARM64AckCheck
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

def successTrace (p : Buffers) : List Event := [⟨p.entry+584,4,[]⟩,⟨p.entry+588,4,[]⟩] ++ returnTrace p

theorem success_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (h : Control a s)
    (pc : s.pc = (buffers a).entry + 584) :
    ∃ t, Steps (buffers a).entry (successTrace (buffers a)) s t ∧ Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 0 0,pc := s.pc+4}
  let v : State := {u with pc := u.pc+8}
  have image := h.image e
  have pcu : u.pc = p.entry + 588 := by
    change s.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have path :=
    scalarStep (s := s) ⟨146,by decide⟩ image h.running pc trivial
      (scalarStep (s := u) ⟨147,by decide⟩ image h.running pcu trivial (.stop v))
  have cv : Control a v := by
    refine ⟨h.running,h.sp,⟨h.fixed.1,?_⟩,h.saved,h.writes⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n0 : j ≠ 0#5 := fun hj => (by decide : ¬18 ≤ (0#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 0 0).read j = _
    simp [RegFile.read,RegFile.write,n0]
  have pcv : v.pc = p.entry + 596 := by
    change u.pc+8 = _
    rw [pcu,BitVec.add_assoc];rfl
  obtain ⟨t,ret,done,same⟩ := return_run e cv pcv (by rw [status,if_pos valid];rfl)
  exact ⟨t,path.append ret,done,same⟩

def beforeSpace (p : Buffers) := startTrace p ++ (spaceSetup p ++ [callEvent p .space])
def afterSpace (a : Invocation os) :=
  let p := buffers a
  clearTrace p (spacePtr a) ++ (readTrace p (spacePtr a) ++ checkTrace p)

theorem through_ack (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (afterSpace a) v t ∧
      AckState a t (if a.input.x.largestAcked = none then 584 else 104) := by
  obtain ⟨s,beginning,h⟩ := start e
  rw [if_neg (Nat.not_lt.mpr valid)] at h
  obtain ⟨u,call,entered⟩ := space_start e valid h
  obtain ⟨es,v,run⟩ := entered.total e z
  obtain ⟨ev,events,_,_⟩ := run.evidence e entered
  subst es
  obtain ⟨m,reset,done⟩ := clear_run e (ev.found e entered)
  obtain ⟨w,rd,state⟩ := ack_read e done
  obtain ⟨t,test,checked⟩ := ack_check e valid state
  exact ⟨u,v,t,beginning.append call,entered,run,reset.append (rd.append test),checked⟩

theorem no_ack_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (noAck : a.input.x.largestAcked = none)
    {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (afterSpace a ++ successTrace (buffers a)) v t ∧ Returned a t ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_ack e valid z
  rw [if_pos noAck] at h
  obtain ⟨t,ret,done,same⟩ := success_run e valid h.toControl h.pc
  refine ⟨u,v,t,first,entered,child,rest.append ret,done,cleared_post a.input valid noAck ?_⟩
  unfold arena
  rw [same]
  exact h.view

end Quic.DetectLoss.Machine.ARM64
