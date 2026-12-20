import Expected.QuicOnClientHelloARM64OctetDecoder
import Expected.QuicOnClientHelloARM64Protocol
import Expected.QuicOnClientHelloARM64Signature
import Proofs.QuicSigalgsOkARM64Baseline
import Proofs.QuicOnClientHelloSignature
import Proofs.QuicOnClientHelloARM64MatchReady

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
open Quic.SigalgsOk (Access)

def signatureLog (p : Profile) (b : Buffers) (payload : Wire) :=
  Quic.SigalgsOk.ARM64.trace (signaturePublic p b payload)

theorem signatureBound (b : Buffers) (p : Profile) (payload : Wire) :
    (signatureLog p b payload).length ≤ 32 + 16 * payload.length :=
  Nat.le_trans (Quic.SigalgsOk.ARM64.traceBound (signaturePublic p b payload) rfl)
    (by simp only [signaturePublic];omega)

private theorem signatureExec (d : Load os.profile) (h : SignatureEntry os d s) :
    ∃ t, Quic.SigalgsOk.ARM64.Executes d.actualEntry
      (Quic.SigalgsOk.ARM64.trace (signatureKey os d s)) s t ∧
      t.pc = SigalgsOk.callReturn d ∧
      (∀ e ∈ Quic.SigalgsOk.ARM64.trace (signatureKey os d s), e.pc ≠ SigalgsOk.callReturn d) ∧
      Quic.SigalgsOk.ARM64.span t = 0 ∧ t.status = .Running ∧
      Quic.SigalgsOk.ARM64.Frame s t ∧
      t.mem = s.mem.write64 (signatureKey os d s).output
        (SigalgsOk.reference (signatureKey os d s).bytes).2 := by
  cases os
  · obtain ⟨t,run,stat,live,frame,store⟩ := Quic.SigalgsOk.ARM64.modelExec .linux d s h
    exact ⟨t,run.1,run.2.1,run.2.2,stat,live,frame,store⟩
  · obtain ⟨t,run,stat,live,frame,store⟩ := Quic.SigalgsOk.ARM64.modelExec .windows d s h
    exact ⟨t,run.1,run.2.1,run.2.2,stat,live,frame,store⟩
  · obtain ⟨t,run,stat,live,frame,store⟩ := Quic.SigalgsOk.ARM64.modelExec .macos d s h
    exact ⟨t,run.1,run.2.1,run.2.2,stat,live,frame,store⟩

theorem executeSignature (e : Loaded l a) (rest : Children Arm64.State) (payload : Wire)
    (cert : SignatureEntry os (a.calls (signatureSite os.profile)) s)
    (key : signatureKey os (a.calls (signatureSite os.profile)) s =
      (signaturePublic os.profile a.b payload)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a (protocolChildren a (signatureChildren a rest))))
      [.nested .signature (.inr (.inr (.inr (.inl (signatureLog os.profile a.b payload)))))] s t ∧
      t.pc = plus a.b.entry (signatureResume os.profile) ∧
      Quic.SigalgsOk.ARM64.span t = 0 ∧ t.status = .Running ∧
      Quic.SigalgsOk.ARM64.Frame s t ∧
      t.mem = s.mem.write64 (slot os.profile a.b 8) (SigalgsOk.reference payload).2 := by
  have base := signatureBase e.located
  have back := (signatureAddresses e.located e.link e.incoming.1).2
  have log := congrArg Quic.SigalgsOk.ARM64.trace key
  have bound := signatureBound a.b os.profile payload
  have pc : s.pc = a.b.child .signature := by rw [base];cases os <;> exact cert.pc
  have ra : s.readReg64 .lr = SigalgsOk.callReturn (a.calls (signatureSite os.profile)) := by
    cases os <;> exact cert.link
  obtain ⟨t,run,ret,early,stat,live,frame,mem⟩ := signatureExec _ cert
  have jump : signatureReturn a s t := by
    unfold signatureReturn;rw [base,ra];exact ⟨_,run,ret,early⟩
  have unique : ∀ v, signatureReturn a s v → t = v := by
    unfold signatureReturn;rw [base,ra]
    rintro v ⟨_,steps,exit,away⟩
    exact (Quic.SigalgsOk.ARM64.uniqueReturn run steps ret exit early away).1
  have witness : signatureWitness a s t (signatureLog os.profile a.b payload) := by
    refine ⟨cert,log.symm,by rw [key];exact bound,?_,ret,?_,frame,stat,live,mem⟩
    · unfold signatureLog;rw [← log];exact run
    · unfold signatureLog;rw [← log];exact early
  rw [key] at mem
  exact ⟨t,.call .signature (signaturePresent _) (congrArg some pc) jump witness unique,
    ret.trans back,stat,live,frame,mem⟩

end Quic.OnClientHello.ARM64
