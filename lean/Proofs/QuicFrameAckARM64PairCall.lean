import Proofs.QuicFrameAckARM64PairRun
namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.TPRead (Stores)
open Quic.TPRead.Registered (count_eq readsImage)

open Quic.TPRead (scratch_width)
open Quic.TPRead.Registered (decodedStatus decodedMemory decoderStatus decoderMemory)

theorem pairCall (e : Loaded l a) (d : PairGrant l a) (z : SingleGrant a) (rest : Children Arm64.State)
    {q : Input} {xs ys : Slots}
    (act : Active a q s 404)
    (bank : Working os.profile a.b m (bytes s.mem) ((112,clipped .extra wire)::xs) ys)
    (away : PairAway os.profile xs)
    (data : Stores (byte (bytes s.mem)) (a.b.slot os.profile) (window .extra wire))
    (inp : reg s 0 = (a.b.slot os.profile))
    (cap : reg s 1 = (arg os.profile a.b 16))
    (dst : reg s 2 = (arg os.profile a.b 24)) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
      [.step (callEvent a.b .extra),
       .nested .pair (.inr (.inr (.inr (.inl (pairLog os.profile a.b wire)))))] s t ∧
      Active a q t 408 ∧
      PairResult os.profile a.b m (bytes t.mem) xs ys wire (some (reg t 0)) ∧
      reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 24 = reg s 24 ∧
      reg t 25 = reg s 25 ∧ reg t 26 = reg s 26 ∧
      (pairLog os.profile a.b wire).length ≤ 240 := by
  let u := invoke a.b .extra s
  have g := e.geometry
  obtain ⟨callPath,start⟩ := launch .extra e act bank
  change Launched a m ((112,clipped .extra wire)::xs) ys .extra u at start
  have word : wordAt (bytes u.mem) (arg os.profile a.b 16) = clipped .extra wire := by
    rw [arg_eq]
    have addr : scratchAt os.profile a.b 16 = cell os.profile a.b 112 := by cases os <;> rfl
    rw [addr]
    exact start.bank.bank.value _ _ List.mem_cons_self
  have ready : PairReady a u wire := by
    refine ⟨start.frame,start.live,start.pc,start.link,start.sp,inp,cap,dst,?_,?_⟩
    · change u.mem.read64 (reg s 1) = _
      rw [cap,read_word _ _ (g.argFit (by decide))]
      exact word
    · intro i hi
      have v := data i hi
      unfold byte at v
      exact (congrArg UInt8.toBitVec (Quic.StreamAdvance.ARM64.bytes_address s.mem
        (Quic.Equal.address (a.b.slot os.profile) i))).symm.trans v
  have base := start.bank.restrict (zs := xs) (fun _ h => List.mem_cons_of_mem _ h)
  obtain ⟨t,run,f,pc,ret,result,limit⟩ := ready.execute e d z rest base away
  obtain ⟨live,stable,sp,kept⟩ := ret
  refine ⟨t,(Route.block callPath (callScope e .extra)).append run,?_,result,?_,?_,?_,?_,?_,limit⟩
  · have vec : t.vregs = u.vregs := by
      have eq := congrArg (fun p : Arm64.State × Address => p.1.vregs) stable
      exact eq
    exact ⟨f,pc,sp.trans act.sp,
      (kept 27 80 (by decide)).trans act.arena,
      (kept 28 88 (by decide)).trans act.work,
      (kept 22 40 (by decide)).trans act.space,
      (kept 19 16 (by decide)).trans act.connection,
      (kept 23 48 (by decide)).trans act.ranges,
      live,vec.trans act.vectors,(show reg t 18 = reg u 18 from congrArg Prod.snd stable).trans act.platform⟩
  · exact kept 20 24 (by decide)
  · exact kept 21 32 (by decide)
  · exact kept 24 56 (by decide)
  · exact kept 25 64 (by decide)
  · exact kept 26 72 (by decide)

end Quic.FrameAck.ARM64
