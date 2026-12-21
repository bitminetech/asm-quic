import Proofs.QuicFrameAckRISCV64DecoderFrame
import Proofs.QuicFrameAckRISCV64Launch

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


open Quic.Slot.Registered (Obs)

variable {l : Load .linuxRV} {a : Invocation}

def headerLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a rest).Log) :=
  (.step (observe a.b.entry 0 a.initial) ::
    (initLog a.b).map Observation.step) ++
    ((setupLog a.b).map Observation.step ++ [.step (callEvent a.b .header),
      .nested .triple (.inl (decoderTrace a .header x.first x.wire))])

theorem throughHeader (e : Loaded l a) (d : DecoderLease a) {x : Packet}
    (valid : x.Valid a.b (bytes a a.initial)) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a rest) (headerLog a x rest) a.initial t ∧
      Active l a x.q t 80 ∧
      HasWord t 19 (a.b.packet + BitVec.ofNat 64 a.b.stop) ∧
      Working .linuxRV a.b (bytes a a.initial) (bytes a t) (held a) [(104,0),(96,x.q.kind)] ∧
      TripleSite.header.Decoded .linuxRV a.b x.first x.wire (bytes a t) (t.regs.get? .x10) ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 := by
  have g := e.geometry
  obtain ⟨u,v,beginPath,setupPath,bank,pkt,bounds,output,stop,act⟩ :=
    setup e valid.args (decoderChildren a rest)
  let s := callStep l.actualEntry 76 (a.b.child .triple) v
  have aligned : (a.b.child .triple).toNat%4 = 0 := by
    rw [← TripleSite.header.entry e.located]
    let k := a.calls (Call.header.index .linuxRV)
    change k.actualEntry.toNat%4 = 0
    have fixed : k.slide = 0 := k.elfFixed (.inr (.inr rfl))
    have linked : k.linkedEntry = V3.Linked.entry .linuxRV := (e.link (Call.header.index .linuxRV)).1
    rw [k.entryIdentity,fixed,linked]
    decide
  obtain ⟨callPath,start⟩ := launch .header e act bank aligned
  change Launched a (bytes a a.initial) (held a) [(104,0),(96,x.q.kind)] .header s at start
  have req (v : Address) (hit : a.b.args.Contains v) :
      bytes a s v.toNat = bytes a a.initial v.toNat :=
    start.frame.protectedBytes e v (.inl hit)
  have firstWord : wordAt (bytes a s) (a.b.request+24) = x.q.first :=
    (sameWord g.args (Quic.HeapAlloc.Registered.inside_offset g.args (d := 24)
      (by change 24+8 ≤ 40;decide) (by decide)) req).trans valid.args.first
  have lastWord : wordAt (bytes a s) (a.b.request+24+8) = BitVec.ofNat 64 a.b.stop := by
    rw [BitVec.add_assoc,show (24 : Address)+8 = 32 by decide]
    exact (sameWord g.args (Quic.HeapAlloc.Registered.inside_offset g.args (d := 32)
      (by change 32+8 ≤ 40;decide) (by decide)) req).trans valid.args.stop
  have ready : DecoderReady a s .header x.first := by
    refine ⟨start.frame,valid.ordered,?_,lastWord,start.pc,start.sp,
      pkt.callKeep (by decide),bounds.callKeep (by decide),output.callKeep (by decide),start.link⟩
    · simpa [TripleSite.args,Packet.first] using firstWord

  obtain ⟨t,run,abi,fr,present,decoded,limit⟩ := runDecoder e d ready valid.bytes rest
  obtain ⟨frame,diff⟩ := decoderFrame (t := t) e d ready abi present fr
  have working := start.bank.workChange (u := bytes a t) g (d := 64) (n := 32)
    (by decide) (by decide) diff (by simp)
  obtain ⟨pc,_,keep⟩ := abi
  have next : t.regs.get? .PC = some (address l.actualEntry 80) := by
    rw [← e.located.entry];exact pc
  have preserve {n : Nat} {w : Address} (val : HasWord v n w)
      (notLink : xreg n ≠ .x1) (stay : ¬ V3.RVBody.scratch (xreg n)) :
      HasWord t n w := by
    have old : HasWord s n w := val.callKeep notLink
    unfold HasWord at *
    split <;> rename_i test
    · simpa only [if_pos test] using old
    · rw [keep _ stay]
      simpa only [if_neg test] using old
  have now : Active l a x.q t 80 :=
    ⟨⟨next,frame⟩,
      preserve act.sp (by decide) (by simp [V3.RVBody.scratch,xreg]),
      preserve act.arena (by decide) (by simp [V3.RVBody.scratch,xreg]),
      preserve act.work (by decide) (by simp [V3.RVBody.scratch,xreg]),
      preserve act.space (by decide) (by simp [V3.RVBody.scratch,xreg]),
      preserve act.connection (by decide) (by simp [V3.RVBody.scratch,xreg]),
      preserve act.ranges (by decide) (by simp [V3.RVBody.scratch,xreg])⟩
  have endPtr := preserve stop (by decide) (by simp [V3.RVBody.scratch,xreg])
  exact ⟨t,beginPath.append ((Route.block setupPath (setupScope e)).append
    ((Route.block callPath (callScope e .header)).append run)),now,endPtr,working,decoded,limit⟩

end Quic.FrameAck.RISCV64
