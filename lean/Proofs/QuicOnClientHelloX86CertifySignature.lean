import Proofs.QuicOnClientHelloSignatureCaller
import Expected.QuicOnClientHelloX86SignatureImage
import Proofs.QuicOnClientHelloX86ExecuteSignature

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
open Quic.StreamFree.Registered (submem subinside)

theorem certifySignature (e : Loaded l a) (z : SignatureImage a)
    (f : Framed a s) (pc : s.rip = a.b.child .signature)
    (live : s.ms = none)
    (sp : s.regs.rsp = a.b.fp os.profile - 8)
    (arg : s.regs.rdi = a.b.stage)
    (cap : s.regs.rsi = slot os.profile a.b 0)
    (out : s.regs.rdx = slot os.profile a.b 8)
    {payload : Wire} (len : payload.length ≤ 4080)
    (count : wordAt (bytes s.mem) (slot os.profile a.b 0) = BitVec.ofNat 64 payload.length)
    (ret : s.mem.readSize .q s.regs.rsp = a.b.entry + 2178)
    (copied : Copied a.b (bytes s.mem) payload payload.length) :
    SignatureEntry os (a.calls (signatureSite os.profile)) s ∧
    signatureKey os (a.calls (signatureSite os.profile)) s = signaturePublic os.profile a.b payload := by
  have g := e.geometry
  have base := signatureBase e.located
  have identity := signatureIdentity e.link
  have back := (signatureAddresses e.located e.link e.incoming.1).2
  have far := signatureOutside e.located e.link e.incoming.1
  have link : SigalgsOk.callReturn (a.calls (signatureSite os.profile)) = a.b.entry + 2178 := by
    rw [back];cases os <;> rfl
  have small : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sizeArg : Quic.SigalgsOk.X86_64.extent s = BitVec.ofNat 64 payload.length := by
    rw [Quic.SigalgsOk.X86_64.extent,cap,read_word _ _ (g.slotValid (i := 0) (by omega) (by decide)),count]
  have bytesArg := copied.signatureSlice s.mem.read (by
    intro v
    rw [show bytes s.mem v.toNat = UInt8.ofBitVec (s.mem.read v) from
      Quic.StreamAdvance.X86_64.bytes_address _ _]
    apply UInt8.toBitVec_inj.mp
    exact BitVec.ofNat_toNat 8 _)
  have key : signatureKey os (a.calls (signatureSite os.profile)) s =
      signaturePublic os.profile a.b payload := by
    change signatureKey os (a.calls (signatureSite os.profile)) s = _
    have fields : signatureKey os (a.calls (signatureSite os.profile)) s =
        (⟨(a.calls (signatureSite os.profile)).actualEntry,s.regs.rdi,s.regs.rsi,
          s.regs.rdx,s.regs.rsp,SigalgsOk.callReturn (a.calls (signatureSite os.profile)),
          (Quic.SigalgsOk.X86_64.extent s).toNat,
          SigalgsOk.slice s.mem.read (s.regs.rdi) ((Quic.SigalgsOk.X86_64.extent s).toNat)⟩ : SigalgsOk.Public) := by
      cases os <;> rfl
    rw [fields,sizeArg,arg,cap,out,sp,back,← base]
    rw [small]
    rw [bytesArg];cases os <;> rfl
  have geometry := g.signature payload len z.code z.apart
  rw [← key] at geometry
  have atPC := pc.trans base
  have returning := ret.trans link.symm
  have image := z.image s f
  rw [base] at image
  have canonicalCode := z.canonicalCode
  rw [base] at canonicalCode
  obtain ⟨ok,_,align⟩ := g.retSlot (by cases os <;> rfl)
  rw [← sp] at align
  have dest : canonical (SigalgsOk.callReturn (a.calls (signatureSite os.profile))) = true := by
    rw [link];exact (e.executable _ (g.site (d := 2178) (by rw [size os];decide))).2
  have data : ∀ v, (SigalgsOk.region s.regs.rdi (Quic.SigalgsOk.X86_64.extent s).toNat).Contains v ∨
      (SigalgsOk.region s.regs.rsi 8).Contains v ∨ (SigalgsOk.region s.regs.rdx 8).Contains v ∨
      (SigalgsOk.region s.regs.rsp 8).Contains v → canonical v = true := by
    rw [arg,cap,out,sp,sizeArg,small]
    intro v hit
    apply (e.writable v _).2
    rcases hit with h|h|h|h
    · refine .inr (.inr (.inl ?_))
      simp only [Region.Contains,SigalgsOk.region,Buffers.staging] at h ⊢
      omega
    · exact .inr (.inl (submem (g.slotInside (i := 0) (by omega) (by decide)) h))
    · exact .inr (.inl (submem (g.slotInside (i := 8) (by omega) (by decide)) h))
    · exact .inr (.inl (submem ok h))
  have caller : SigalgsOk.LoadedCaller (a.calls (signatureSite os.profile)) s.mem.read := by
    apply signatureCaller g e.located e.link e.incoming.1
    cases os <;> exact (Framed.text e f).wrapper
  refine ⟨?_,key⟩
  cases os <;> exact ⟨identity,caller,geometry,atPC,live,image,align,returning,dest,canonicalCode,data,far⟩

end Quic.OnClientHello.X86_64
