import Proofs.QuicFrameAckX86DecoderFrame
import Proofs.QuicFrameAckX86Launch

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamAdvance.X86_64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000


open Quic.Slot.Registered (Obs)

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def headerLog (a : Invocation os) (x : Packet) (rest : Children Cpu) :
    List (Observation (decoderChildren a rest).Log) :=
  (.step (firstEvent a.b) ::
    (initLog os.profile a.b).map Observation.step) ++
    ((setupLog os a.b).map Observation.step ++ [.step (callEvent os.profile a.b .header),
      .nested .triple (.inl (decoderTrace a .header x.first x.wire))])

theorem throughHeader (e : Loaded l a) (d : DecoderLease a) {x : Packet}
    (valid : x.Valid a.b (bytes a.initial.mem)) (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b (decoderChildren a rest) (headerLog a x rest) a.initial t ∧
      Active a x.q t 99 ∧
      t.regs.r12 = a.b.packet + BitVec.ofNat 64 a.b.stop ∧
      Working os.profile a.b (bytes a.initial.mem) (bytes t.mem) (held a) [(104,0),(96,x.q.kind)] ∧
      TripleSite.header.Decoded os.profile a.b x.first x.wire (bytes t.mem) (some t.regs.rax) ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 := by
  have g := e.geometry
  obtain ⟨u,v,beginPath,setupPath,bank,pkt,bounds,output,stop,act⟩ :=
    setup e valid.args (decoderChildren a rest)
  let s := invoke a.b .header v
  have canon : canonical (a.b.child .triple) = true := (d.exec _
    (by simp [tripleCode,Region.Contains];cases os <;> decide)).2
  obtain ⟨callPath,start⟩ := launch .header e act bank canon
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
      pkt,bounds,output,?_,start.direction⟩
    · simpa [TripleSite.args,Packet.first] using firstWord
    · rw [← start.sp,start.link]
      cases os <;> rfl
  obtain ⟨t,run,abi,fr,decoded,limit⟩ := runDecoder e d ready valid.bytes rest
  obtain ⟨frame,diff⟩ := decoderFrame (t := t) e d ready fr
  have working := start.bank.workChange (u := bytes t.mem) g (d := 64) (n := 32)
    (by decide) (by decide) diff (by simp)
  obtain ⟨live,pc,sp,ambient,keep⟩ := abi
  have top : t.regs.rsp = a.b.fp os.profile := by
    change t.regs.rsp = v.regs.rsp-8+8 at sp
    rw [sp,BitVec.sub_add_cancel,act.sp]
  have k12 : t.regs.r12 = v.regs.r12 := keep .r12 (by simp [Quic.HeapAlloc.X86_64.preserved])
  have k13 : t.regs.r13 = v.regs.r13 := keep .r13 (by simp [Quic.HeapAlloc.X86_64.preserved])
  have k14 : t.regs.r14 = v.regs.r14 := keep .r14 (by simp [Quic.HeapAlloc.X86_64.preserved])
  have k15 : t.regs.r15 = v.regs.r15 := keep .r15 (by simp [Quic.HeapAlloc.X86_64.preserved])
  have kb : t.regs.rbx = v.regs.rbx := keep .rbx (by simp [Quic.HeapAlloc.X86_64.preserved])
  have next : t.rip = a.b.entry+99 := by
    change t.rip = (TripleSite.header.args os.profile a.b x.first).ret at pc
    cases os <;> exact pc
  have now : Active a x.q t 99 :=
    ⟨frame,next,top,k15.trans act.arena,k14.trans act.work,k13.trans act.space,kb.trans act.connection,
      live,(congrArg Prod.fst ambient).trans act.direction,ambient.trans act.ambient⟩
  have endPtr := k12.trans stop
  exact ⟨t,beginPath.append ((Route.block setupPath (setupScope e)).append
    ((Route.block callPath (callScope e .header)).append run)),now,endPtr,working,decoded,limit⟩

end Quic.FrameAck.X86_64
