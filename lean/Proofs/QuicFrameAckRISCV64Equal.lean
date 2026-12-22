import Proofs.QuicFrameAckRISCV64Budget
import Proofs.QuicOnAckRISCV64Equal
import Proofs.QuicV2RISCV64Equal
import Proofs.QuicV3RISCV64Equal
import Proofs.QuicVgetRISCV64Baseline
import Proofs.QuicFrameAckLinked
import Expected.QuicFrameAckRISCV64Machine
import Proofs.QuicFrameAckClaim

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

open Quic.OnAck.Registered (Batch)

open Quic.Baseline (Equal Address)

theorem childProof : contracts := by
  exact ⟨V3.RVBody.linux_equal,
      Space.RISCV64.linux_equal,
      Vget.RISCV64.linux_equal,
      V2.RISCV64.linux_equal,
      OnAck.RISCV64.linux_equal⟩

theorem Concluded.post {z : Recovery a} {x : Packet} {d : Batch}
    {loss : DetectLoss.Expected.Input} {es : RecoveryTrace} {t : RAMMachine}
    (h : Concluded z x d loss es t) :
    restores a t ∧ registered.status t = some 0 ∧
    Effect .linuxRV a.b z.b x d loss (bytes a a.initial) (bytes a t) ∧
    ∀ v : Quic.Baseline.Address, untouched .linuxRV a.b v → bytes a t v.toNat = bytes a a.initial v.toNat := by
  unfold Concluded at h
  unfold Effect
  cases eq : x.result with
  | ack n q =>
    rw [eq] at h
    obtain ⟨abi,status,next,err,stored,keep⟩ := h.2
    rw [eq] at next err
    exact ⟨abi,status,⟨next,err,stored⟩,keep⟩
  | _ =>
    rw [eq] at h
    obtain ⟨abi,status,next,err,fixed,keep⟩ := h.2
    exact ⟨abi,status,⟨next,err,fixed⟩,keep⟩

theorem checked (g : Guest) (e : registered.loaded l g) :
    ∃ (es : RecoveryTrace) (t : RAMMachine), registered.returned g t ∧
      (∀ u, registered.returned g u → t = u) ∧
      Final registered g t ∧
      registered.checked g (plan g.recovery g.packet es) t ∧
      Concluded g.recovery g.packet g.batch g.loss es t := by
  change Loaded l g.call ∧ DecoderLease g.call ∧
    Nonempty (SpaceImage g.call) ∧ SingleGrant g.call ∧ PairGrant l g.call ∧
    EndValid g.call.b ∧ g.packet.Valid g.call.b (bytes g.call g.call.initial) ∧
    Owner .linuxRV g.call.b g.recovery.b g.packet (bytes g.call g.call.initial) g.batch g.loss at e
  obtain ⟨ok,dec,⟨space⟩,v,pr,edge,valid,owner⟩ := e
  obtain ⟨es,t,route,done⟩ := total ok g.recovery dec valid owner space v pr edge
  obtain ⟨abi,status,delivery,keep⟩ := done.post
  obtain ⟨returned,unique⟩ := route.complete ok.geometry.separate deterministic abi.1
  exact ⟨es,t,returned,unique,⟨ok.geometry,⟨plan g.recovery g.packet es,route,
    planBound g.recovery done⟩,abi,status,delivery,⟨edge,valid,valid.bounds ok.geometry⟩,
    keep⟩,route,done⟩

theorem baseline : Equal (requirements registered) := by
  apply Registered.implements _ childProof
  · intro l g e
    obtain ⟨_,t,ret,unique,_⟩ := checked (l := l) g e
    exact ⟨t,ret,unique⟩
  · intro l g t e ret
    obtain ⟨_,s,_,unique,post,_⟩ := checked (l := l) g e
    exact unique t ret ▸ post
  · intro l left t l' right u e h e' h' vis
    change Guest at left right
    obtain ⟨es,v,_,one,post,route,done⟩ := checked (l := l) left e
    obtain ⟨fs,w,_,two,post',route',done'⟩ := checked (l := l') right e'
    rw [← one t h,← two u h']
    refine ⟨plan left.recovery left.packet es,plan right.recovery right.packet fs,
      route,route',post.status.trans post'.status.symm,?_⟩
    obtain ⟨a,z,x,d,loss⟩ := left
    obtain ⟨a',z',x',d',loss'⟩ := right
    change a.b = a'.b ∧ z.b = z'.b ∧ x = x' ∧ d = d' ∧
      Shared .linuxRV a.b z.b x d (bytes a a.initial) (bytes a' a'.initial) loss loss' at vis
    obtain ⟨eq,buf,rfl,rfl,shared⟩ := vis
    exact traceEqual z z' eq buf shared done done'

theorem linux_equal : LinuxExpected := baseline

end Quic.FrameAck.RISCV64
