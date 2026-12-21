import Expected.QuicPacketBuildMachine
import Proofs.QuicPacketBuildExamples
import Proofs.QuicPacketBuildFrameData
import Proofs.QuicPut24Contract

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 3000000
set_option maxRecDepth 50000

variable {p : Profile} (m : Machine p)

structure Final (g : m.Guest) (t : m.CPU) : Prop where
  geometry : Geometry p (m.buffers g)
  path : ∃ es, m.checked g es t ∧ cost m.charge es ≤ budget (m.buffers g)
  abi : m.abi g t
  status : m.status t = some 0
  delivery : Delivery (m.buffers g) (asByte (before m g)) (result m g)
    0 (asWord (m.memory g t)) (asByte (m.memory g t))
  keep : ∀ v, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

theorem implements (calls : m.callees) (progress : FirstReturn m)
    (post : Across m (Final m)) (trace : Agrees m id) : Equal (requirements m) := by
  have acc : Covered m := fun l g t e h =>
    ⟨(post l g t e h).geometry,(post l g t e h).path⟩
  have abi : Across m m.abi := fun l g t e h => (post l g t e h).abi
  have ref : Results m := fun l g t e h => ⟨(post l g t e h).status,(post l g t e h).delivery⟩
  have room : Limits m := by
    intro l g t e h
    let b := m.buffers g
    have valid := (post l g t e h).geometry.referenceValid (before m g)
    have acc := valid.accounting
    have len : (readRequest b (before m g)).frames.crypto.length = b.cryptoSize := by
      simp [readRequest,request,frames,StreamRead.snapshot]
    have credit := acc.credit
    simp only [frameRequest,readRequest,request,frames,initial,AppFrames.initial] at credit
    exact ⟨valid.capacity,valid.numberStep,acc.count,acc.sent,credit,acc.monotone,
      Nat.le_trans acc.available (Nat.le_of_eq len)⟩
  have protect : Preserved m := fun l g t e h => (post l g t e h).keep
  have timing : ∀ price : Events m → Nat, Agrees m price := by
    intro price l g t k h u e r f s vis
    obtain ⟨es,fs,left,right,code,same⟩ := trace l g t k h u e r f s vis
    exact ⟨es,fs,left,right,code,congrArg price same⟩
  have footprint := And.intro protect acc
  have execution := And.intro progress acc
  have disclosure := And.intro ref (And.intro protect trace)
  exact ⟨ref,room,ref,⟨protect,ref⟩,ref,⟨ref,room⟩,footprint,⟨ref,protect⟩,
    ⟨execution,acc⟩,acc,acc,ref,acc,⟨calls,acc,examples p⟩,⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,
    ⟨footprint,acc⟩,acc,execution,⟨execution,acc⟩,disclosure,trace,trace,timing,disclosure,timing,
    acc,⟨ref,acc⟩,acc,acc⟩

end Quic.PacketBuild.Registered
