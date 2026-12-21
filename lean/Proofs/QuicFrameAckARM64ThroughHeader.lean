import Proofs.QuicFrameAckARM64DecoderFrame
import Proofs.QuicFrameAckARM64Launch

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamAdvance.ARM64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000


open Quic.Slot.Registered (Obs)

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def headerLog (a : Invocation os) (x : Packet) (rest : Children Arm64.State) :
    List (Observation (decoderChildren a rest).Log) :=
  (.step (firstEvent a.b) ::
    (initLog os.profile a.b).map Observation.step) ++
    ((setupLog os a.b).map Observation.step ++ [.step (callEvent a.b .header),
      .nested .triple (.inl (decoderTrace a .header x.first x.wire))])

theorem throughHeader (e : Loaded l a) (d : DecoderLease a) {x : Packet}
    (valid : x.Valid a.b (bytes a.initial.mem)) (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (decoderChildren a rest) (headerLog a x rest) a.initial t ∧
      Active a x.q t 84 ∧
      reg t 21 = a.b.packet + BitVec.ofNat 64 a.b.stop ∧
      Working os.profile a.b (bytes a.initial.mem) (bytes t.mem) (held a) [(104,0),(96,x.q.kind)] ∧
      TripleSite.header.Decoded os.profile a.b x.first x.wire (bytes t.mem) (some (reg t 0)) ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 := by
  have g := e.geometry
  obtain ⟨u,v,beginPath,setupPath,bank,pkt,bounds,output,stop,act⟩ :=
    setup e valid.args (decoderChildren a rest)
  let s := invoke a.b .header v

  obtain ⟨callPath,start⟩ := launch .header e act bank
  change Launched a (bytes a.initial.mem) (held a) [(104,0),(96,x.q.kind)] .header s at start
  have req (v : Address) (hit : a.b.args.Contains v) :
      bytes s.mem v.toNat = bytes a.initial.mem v.toNat :=
    start.frame.outside v (g.protectedRead (by simp) hit)
  have firstWord : wordAt (bytes s.mem) (a.b.request+24) = x.q.first :=
    (sameWord g.args (Quic.HeapAlloc.Registered.inside_offset g.args (d := 24)
      (by change 24+8 ≤ 40;decide) (by decide)) req).trans valid.args.first
  have lastWord : wordAt (bytes s.mem) (a.b.request+24+8) = BitVec.ofNat 64 a.b.stop := by
    rw [BitVec.add_assoc,show (24 : Address)+8 = 32 by decide]
    exact (sameWord g.args (Quic.HeapAlloc.Registered.inside_offset g.args (d := 32)
      (by change 32+8 ≤ 40;decide) (by decide)) req).trans valid.args.stop
  have ready : DecoderReady a s .header x.first := by
    refine ⟨start.frame,valid.ordered,?_,lastWord,start.pc,start.live,start.sp,
      pkt,bounds,output,?_⟩
    · simpa [TripleSite.args,Packet.first] using firstWord
    · cases os <;> exact start.link
  obtain ⟨t,run,abi,fr,decoded,limit⟩ := runDecoder e d ready valid.bytes rest
  obtain ⟨frame,diff⟩ := decoderFrame (t := t) e d ready fr
  have working := start.bank.workChange (u := bytes t.mem) g (d := 64) (n := 32)
    (by decide) (by decide) diff (by simp)
  obtain ⟨live,pc,sp,ambient,keep⟩ := abi
  have next : t.pc = a.b.entry+84 := by
    change t.pc = (TripleSite.header.args os.profile a.b x.first).ret at pc
    cases os <;> exact pc
  have now : Active a x.q t 84 :=
    ⟨frame,next,sp.trans act.sp,(keep 27 (by decide) (by decide)).trans act.arena,
      (keep 28 (by decide) (by decide)).trans act.work,
      (keep 22 (by decide) (by decide)).trans act.space,
      (keep 19 (by decide) (by decide)).trans act.connection,
      (keep 23 (by decide) (by decide)).trans act.ranges,live,
      (congrArg Prod.fst ambient).trans act.vectors,(keep 18 (by decide) (by decide)).trans act.platform⟩
  have endPtr : reg t 21 = a.b.packet + BitVec.ofNat 64 a.b.stop :=
    (keep 21 (by decide) (by decide)).trans stop
  exact ⟨t,beginPath.append ((Route.block setupPath (setupScope e)).append
    ((Route.block callPath (callScope e .header)).append run)),now,endPtr,working,decoded,limit⟩

end Quic.FrameAck.ARM64
