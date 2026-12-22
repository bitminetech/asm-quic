import Proofs.QuicFrameAckARM64Budget
import Proofs.QuicOnAckARM64Equal
import Proofs.QuicV2ARM64Equal
import Proofs.QuicV3ARM64Equal
import Proofs.QuicVgetARM64Baseline
import Proofs.QuicFrameAckLinked
import Expected.QuicFrameAckARM64Machine
import Proofs.QuicFrameAckClaim

noncomputable section
namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

open Quic.OnAck.Registered (Batch)

open Quic.Baseline (Equal Address)

theorem childProof (os : OS) : contracts os := by
  cases os with
  | linux => exact ⟨V3.ARM64.linux_equal,
      Space.ARM64.linux_equal,
      Vget.ARM64.linux_equal,
      V2.ARM64.linux_equal,
      OnAck.ARM64.linux_equal⟩
  | windows => exact ⟨V3.ARM64.windows_equal,
      Space.ARM64.windows_equal,
      Vget.ARM64.windows_equal,
      V2.ARM64.windows_equal,
      OnAck.ARM64.windows_equal⟩
  | macos => exact ⟨V3.ARM64.macos_equal,
      Space.ARM64.macos_equal,
      Vget.ARM64.macos_equal,
      V2.ARM64.macos_equal,
      OnAck.ARM64.macos_equal⟩

theorem Concluded.post {z : Recovery a} {x : Packet} {d : Batch}
    {loss : DetectLoss.Expected.Input} {es : RecoveryTrace} {t : Arm64.State}
    (h : Concluded z x d loss es t) :
    restores a t ∧ (registered os).status t = some 0 ∧
    Effect os.profile a.b z.b x d loss (bytes a.initial.mem) (bytes t.mem) ∧
    ∀ v : Quic.Baseline.Address, untouched os.profile a.b v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
  unfold Concluded at h
  unfold Effect
  cases eq : x.result with
  | ack n q =>
    rw [eq] at h
    obtain ⟨abi,status,next,err,stored,keep⟩ := h.2
    rw [eq] at next err
    exact ⟨abi,congrArg some status,⟨next,err,stored⟩,keep⟩
  | _ =>
    rw [eq] at h
    obtain ⟨abi,status,next,err,fixed,keep⟩ := h.2
    exact ⟨abi,congrArg some status,⟨next,err,fixed⟩,keep⟩

theorem checked (g : Guest os) (e : (registered os).loaded l g) :
    ∃ (es : RecoveryTrace) (t : Arm64.State), (registered os).returned g t ∧
      (∀ u, (registered os).returned g u → t = u) ∧
      Final (registered os) g t ∧
      (registered os).checked g (plan g.recovery g.packet es) t ∧
      Concluded g.recovery g.packet g.batch g.loss es t := by
  change Loaded l g.call ∧ DecoderLease g.call ∧
    SpaceImage g.call ∧ SingleGrant g.call ∧ PairGrant l g.call ∧
    EndValid g.call.b ∧ g.packet.Valid g.call.b (bytes g.call.initial.mem) ∧
    Owner os.profile g.call.b g.recovery.b g.packet (bytes g.call.initial.mem) g.batch g.loss at e
  obtain ⟨ok,dec,space,v,pr,edge,valid,owner⟩ := e
  obtain ⟨es,t,route,done⟩ := total ok g.recovery dec valid owner space v pr edge
  obtain ⟨abi,status,delivery,keep⟩ := done.post
  obtain ⟨returned,unique⟩ := route.complete ok.geometry.separate deterministic (congrArg some abi.1)
  exact ⟨es,t,returned,unique,⟨ok.geometry,⟨plan g.recovery g.packet es,route,
    planBound g.recovery done⟩,abi,status,delivery,⟨edge,valid,valid.bounds ok.geometry⟩,
    keep⟩,route,done⟩

theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  apply Registered.implements _ (childProof os)
  · intro l g e
    obtain ⟨_,t,ret,unique,_⟩ := checked (l := l) g e
    exact ⟨t,ret,unique⟩
  · intro l g t e ret
    obtain ⟨_,s,_,unique,post,_⟩ := checked (l := l) g e
    exact unique t ret ▸ post
  · intro l left t l' right u e h e' h' vis
    change Guest os at left right
    obtain ⟨es,v,_,one,post,route,done⟩ := checked (l := l) left e
    obtain ⟨fs,w,_,two,post',route',done'⟩ := checked (l := l') right e'
    rw [← one t h,← two u h']
    refine ⟨plan left.recovery left.packet es,plan right.recovery right.packet fs,
      route,route',post.status.trans post'.status.symm,?_⟩
    obtain ⟨a,z,x,d,loss⟩ := left
    obtain ⟨a',z',x',d',loss'⟩ := right
    change a.b = a'.b ∧ z.b = z'.b ∧ x = x' ∧ d = d' ∧
      Shared os.profile a.b z.b x d (bytes a.initial.mem) (bytes a'.initial.mem) loss loss' at vis
    obtain ⟨eq,buf,rfl,rfl,shared⟩ := vis
    exact traceEqual z z' eq buf shared done done'

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.FrameAck.ARM64
