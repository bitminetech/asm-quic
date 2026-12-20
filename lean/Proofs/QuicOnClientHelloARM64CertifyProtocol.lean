import Expected.QuicOnClientHelloARM64ProtocolImage
import Proofs.QuicOnClientHelloARM64ExecuteProtocol

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)
open Quic.StreamFree.Registered (submem subinside)

theorem certifyProtocol (e : Loaded l a) (z : ProtocolImage a)
    (f : Framed a s) (pc : s.pc = a.b.child .alpn)
    (live : s.status = .Running)
    (sp : s.sp = a.b.fp os.profile)
    (arg : Quic.AlpnLibp2p.ARM64.span s = a.b.stage)
    (cap : Quic.AlpnLibp2p.ARM64.count s = slot os.profile a.b 0)
    (out : Quic.AlpnLibp2p.ARM64.output s = slot os.profile a.b 8)
    {payload : Wire} (len : payload.length ≤ 4080)
    (count : wordAt (bytes s.mem) (slot os.profile a.b 0) = BitVec.ofNat 64 payload.length)
    (ret : s.readReg64 .lr = a.b.entry + 1836)
    (copied : Copied a.b (bytes s.mem) payload payload.length) :
    ProtocolEntry os (a.calls (protocolSite os.profile)) s ∧
    protocolKey os (a.calls (protocolSite os.profile)) s = protocolPublic os.profile a.b payload := by
  have g := e.geometry
  have base := protocolBase e.located
  have identity := protocolIdentity e.link
  have back := (protocolAddresses e.located e.link e.incoming.1).2
  have far := protocolOutside e.located e.link e.incoming.1
  have link : AlpnLibp2p.callReturn (a.calls (protocolSite os.profile)) = a.b.entry + 1836 := by
    rw [back];cases os <;> rfl
  have small : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sizeArg : Quic.AlpnLibp2p.ARM64.extent s = payload.length := by
    rw [Quic.AlpnLibp2p.ARM64.extent,cap,read_word _ _ (g.slotValid (i := 0) (by omega) (by decide)),count,small]
  have bytesArg := copied.slice s.mem.read8 (by
    intro v
    rw [show bytes s.mem v.toNat = UInt8.ofBitVec (s.mem.read8 v) from
      Quic.StreamAdvance.ARM64.bytes_address _ _]
    apply UInt8.toBitVec_inj.mp
    exact BitVec.ofNat_toNat 8 _)
  have key : protocolKey os (a.calls (protocolSite os.profile)) s =
      protocolPublic os.profile a.b payload := by
    change protocolKey os (a.calls (protocolSite os.profile)) s = _
    have fields : protocolKey os (a.calls (protocolSite os.profile)) s =
        (⟨(a.calls (protocolSite os.profile)).actualEntry,Quic.AlpnLibp2p.ARM64.span s,Quic.AlpnLibp2p.ARM64.count s,
          Quic.AlpnLibp2p.ARM64.output s,s.sp,AlpnLibp2p.callReturn (a.calls (protocolSite os.profile)),
          Quic.AlpnLibp2p.ARM64.extent s,
          AlpnLibp2p.slice s.mem.read8 (Quic.AlpnLibp2p.ARM64.span s) (Quic.AlpnLibp2p.ARM64.extent s)⟩ : AlpnLibp2p.Public) := by
      cases os <;> rfl
    rw [fields,sizeArg,arg,cap,out,sp,back,← base]
    rw [bytesArg,protocolPublic,show BitVec.ofNat 64 os.profile.stack = 0 by cases os <;> rfl,show a.b.fp os.profile - (0 : Address) = a.b.fp os.profile by simp]
  have geometry := g.protocol payload len z.code z.apart
  rw [← key] at geometry
  have atPC := pc.trans base
  have returning := ret.trans link.symm
  have image := z.image s ⟨Quic.StreamAdvance.ARM64.MemoryFrame.outside f,Quic.StreamAdvance.ARM64.MemoryFrame.perm f⟩
  rw [base] at image
  have readable : s.mem.canRead (Quic.AlpnLibp2p.ARM64.count s) 8 = true := by
    rw [cap];exact Framed.read e f _ _ (.inr (.inr (.inl (subinside (Geometry.scratchStack _ _)
      (g.slotInside (i := 0) (by omega) (by decide))))))
  have wire : ∀ j < Quic.AlpnLibp2p.ARM64.extent s,
      s.mem.canRead (AlpnLibp2p.address (Quic.AlpnLibp2p.ARM64.span s) j) 1 = true := by
    rw [sizeArg,arg]
    intro j hj
    exact Framed.read e f _ _ (.inr (.inr (.inr (.inl (g.stage_byte (Nat.lt_of_lt_of_le hj len)).1))))
  have writable : s.mem.canWrite (Quic.AlpnLibp2p.ARM64.output s) 8 = true := by
    rw [out];exact Framed.write e f _ _ (g.slotWord (i := 8) (by omega))
  have aligned : s.sp.toNat % 16 = 0 := by rw [sp,g.fp_aligned]
  have dest : (AlpnLibp2p.callReturn (a.calls (protocolSite os.profile))).toNat % 4 = 0 ∧
      s.mem.canExec (AlpnLibp2p.callReturn (a.calls (protocolSite os.profile))) 4 = true := by
    rw [link]
    have h := (Framed.text e f).wrapper ⟨459,by decide⟩
    exact ⟨h.1,h.2.1⟩
  refine ⟨?_,key⟩
  cases os <;> exact ⟨identity,geometry,atPC,live,image,readable,wire,writable,aligned,
    returning,dest.1,dest.2,far⟩

end Quic.OnClientHello.ARM64
