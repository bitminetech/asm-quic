import Proofs.QuicOnClientHelloSignatureCaller
import Expected.QuicOnClientHelloARM64SignatureImage
import Proofs.QuicOnClientHelloARM64ExecuteSignature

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

theorem certifySignature (e : Loaded l a) (z : SignatureImage a)
    (f : Framed a s) (pc : s.pc = a.b.child .signature)
    (live : s.status = .Running)
    (sp : s.sp = a.b.fp os.profile)
    (arg : Quic.SigalgsOk.ARM64.span s = a.b.stage)
    (cap : Quic.SigalgsOk.ARM64.count s = slot os.profile a.b 0)
    (out : Quic.SigalgsOk.ARM64.output s = slot os.profile a.b 8)
    {payload : Wire} (len : payload.length ≤ 4080)
    (count : wordAt (bytes s.mem) (slot os.profile a.b 0) = BitVec.ofNat 64 payload.length)
    (ret : s.readReg64 .lr = a.b.entry + 1744)
    (copied : Copied a.b (bytes s.mem) payload payload.length) :
    SignatureEntry os (a.calls (signatureSite os.profile)) s ∧
    signatureKey os (a.calls (signatureSite os.profile)) s = signaturePublic os.profile a.b payload := by
  have g := e.geometry
  have base := signatureBase e.located
  have identity := signatureIdentity e.link
  have back := (signatureAddresses e.located e.link e.incoming.1).2
  have far := signatureOutside e.located e.link e.incoming.1
  have link : SigalgsOk.callReturn (a.calls (signatureSite os.profile)) = a.b.entry + 1744 := by
    rw [back];cases os <;> rfl
  have small : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sizeArg : Quic.SigalgsOk.ARM64.extent s = payload.length := by
    rw [Quic.SigalgsOk.ARM64.extent,cap,read_word _ _ (g.slotValid (i := 0) (by omega) (by decide)),count,small]
  have bytesArg := copied.signatureSlice s.mem.read8 (by
    intro v
    rw [show bytes s.mem v.toNat = UInt8.ofBitVec (s.mem.read8 v) from
      Quic.StreamAdvance.ARM64.bytes_address _ _]
    apply UInt8.toBitVec_inj.mp
    exact BitVec.ofNat_toNat 8 _)
  have key : signatureKey os (a.calls (signatureSite os.profile)) s =
      signaturePublic os.profile a.b payload := by
    change signatureKey os (a.calls (signatureSite os.profile)) s = _
    have fields : signatureKey os (a.calls (signatureSite os.profile)) s =
        (⟨(a.calls (signatureSite os.profile)).actualEntry,Quic.SigalgsOk.ARM64.span s,Quic.SigalgsOk.ARM64.count s,
          Quic.SigalgsOk.ARM64.output s,s.sp,SigalgsOk.callReturn (a.calls (signatureSite os.profile)),
          Quic.SigalgsOk.ARM64.extent s,
          SigalgsOk.slice s.mem.read8 (Quic.SigalgsOk.ARM64.span s) (Quic.SigalgsOk.ARM64.extent s)⟩ : SigalgsOk.Public) := by
      cases os <;> rfl
    rw [fields,sizeArg,arg,cap,out,sp,back,← base]
    rw [bytesArg,signaturePublic,show BitVec.ofNat 64 os.profile.stack = 0 by cases os <;> rfl,show a.b.fp os.profile - (0 : Address) = a.b.fp os.profile by simp]
  have geometry := g.signature payload len z.code z.apart
  rw [← key] at geometry
  have atPC := pc.trans base
  have returning := ret.trans link.symm
  have image := z.image s ⟨Quic.StreamAdvance.ARM64.MemoryFrame.outside f,Quic.StreamAdvance.ARM64.MemoryFrame.perm f⟩
  rw [base] at image
  have readable : s.mem.canRead (Quic.SigalgsOk.ARM64.count s) 8 = true := by
    rw [cap];exact Framed.read e f _ _ (.inr (.inr (.inl (subinside (Geometry.scratchStack _ _)
      (g.slotInside (i := 0) (by omega) (by decide))))))
  have wire : ∀ j < Quic.SigalgsOk.ARM64.extent s,
      s.mem.canRead (SigalgsOk.address (Quic.SigalgsOk.ARM64.span s) j) 1 = true := by
    rw [sizeArg,arg]
    intro j hj
    exact Framed.read e f _ _ (.inr (.inr (.inr (.inl (g.stage_byte (Nat.lt_of_lt_of_le hj len)).1))))
  have writable : s.mem.canWrite (Quic.SigalgsOk.ARM64.output s) 8 = true := by
    rw [out];exact Framed.write e f _ _ (g.slotWord (i := 8) (by omega))
  have aligned : s.sp.toNat % 16 = 0 := by rw [sp,g.fp_aligned]
  have dest : (SigalgsOk.callReturn (a.calls (signatureSite os.profile))).toNat % 4 = 0 ∧
      s.mem.canExec (SigalgsOk.callReturn (a.calls (signatureSite os.profile))) 4 = true := by
    rw [link]
    have h := (Framed.text e f).wrapper ⟨436,by decide⟩
    exact ⟨h.1,h.2.1⟩
  have caller : SigalgsOk.LoadedCaller (a.calls (signatureSite os.profile)) s.mem.read8 := by
    apply signatureCaller g e.located e.link e.incoming.1
    exact (Framed.text e f).linked
  refine ⟨?_,key⟩
  cases os <;> exact ⟨identity,caller,geometry,atPC,live,image,readable,wire,writable,aligned,
    returning,dest.1,dest.2,far⟩

end Quic.OnClientHello.ARM64
