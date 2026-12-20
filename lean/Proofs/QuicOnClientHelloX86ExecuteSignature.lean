import Expected.QuicOnClientHelloX86OctetDecoder
import Expected.QuicOnClientHelloX86Protocol
import Expected.QuicOnClientHelloX86Signature
import Proofs.QuicSigalgsOkX86_64Baseline
import Proofs.QuicOnClientHelloSignature
import Proofs.QuicOnClientHelloX86MatchReady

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
open Quic.SigalgsOk (Access)

def signatureLog (p : Profile) (b : Buffers) (payload : Wire) :=
  Quic.SigalgsOk.X86_64.trace (signaturePublic p b payload)

theorem signatureBound (b : Buffers) (p : Profile) (payload : Wire) :
    (signatureLog p b payload).length ≤ 32 + 16 * payload.length :=
  Nat.le_trans (Quic.SigalgsOk.X86_64.traceBound (signaturePublic p b payload) rfl)
    (by simp only [signaturePublic];omega)

private theorem signatureExec (d : Load os.profile) (h : SignatureEntry os d s) :
    ∃ t, Quic.SigalgsOk.X86_64.Executes d.actualEntry
      (Quic.SigalgsOk.X86_64.trace (signatureKey os d s)) s t ∧
      t.rip = SigalgsOk.callReturn d ∧
      (∀ e ∈ Quic.SigalgsOk.X86_64.trace (signatureKey os d s), e.pc ≠ SigalgsOk.callReturn d) ∧
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      Quic.SigalgsOk.X86_64.Frame s t ∧
      t.mem = s.mem.writeSize .q (signatureKey os d s).output
        (SigalgsOk.reference (signatureKey os d s).bytes).2 := by
  cases os
  · obtain ⟨t,run,stat,live,stack,frame,store⟩ := Quic.SigalgsOk.X86_64.modelExec .linux d s h
    exact ⟨t,run.1,run.2.1,run.2.2,stat,live,stack,frame,store⟩
  · obtain ⟨t,run,stat,live,stack,frame,store⟩ := Quic.SigalgsOk.X86_64.modelExec .macos d s h
    exact ⟨t,run.1,run.2.1,run.2.2,stat,live,stack,frame,store⟩
  · obtain ⟨t,run,stat,live,stack,frame,store⟩ := Quic.SigalgsOk.X86_64.modelExec .windows d s h
    exact ⟨t,run.1,run.2.1,run.2.2,stat,live,stack,frame,store⟩

theorem executeSignature (e : Loaded l a) (rest : Children Cpu) (payload : Wire)
    (cert : SignatureEntry os (a.calls (signatureSite os.profile)) s)
    (key : signatureKey os (a.calls (signatureSite os.profile)) s =
      (signaturePublic os.profile a.b payload)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a (protocolChildren a (signatureChildren a rest))))
      [.nested .signature (.inr (.inr (.inr (.inl (signatureLog os.profile a.b payload)))))] s t ∧
      t.rip = plus a.b.entry (signatureResume os.profile) ∧
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      Quic.SigalgsOk.X86_64.Frame s t ∧
      t.mem = s.mem.writeSize .q (slot os.profile a.b 8) (SigalgsOk.reference payload).2 := by
  have base := signatureBase e.located
  have back := (signatureAddresses e.located e.link e.incoming.1).2
  have log := congrArg Quic.SigalgsOk.X86_64.trace key
  have bound := signatureBound a.b os.profile payload
  have pc : s.rip = a.b.child .signature := by rw [base];cases os <;> exact cert.pc
  have ra : s.mem.readSize .q s.regs.rsp = SigalgsOk.callReturn (a.calls (signatureSite os.profile)) := by
    cases os <;> exact cert.returnWord
  obtain ⟨t,run,ret,early,stat,live,stack,frame,mem⟩ := signatureExec _ cert
  have jump : signatureReturn a s t := by
    unfold signatureReturn;rw [base,ra];exact ⟨_,run,ret,early⟩
  have unique : ∀ v, signatureReturn a s v → t = v := by
    unfold signatureReturn;rw [base,ra]
    rintro v ⟨_,steps,exit,away⟩
    exact (Quic.SigalgsOk.X86_64.uniqueReturn run steps ret exit early away).1
  have witness : signatureWitness a s t (signatureLog os.profile a.b payload) := by
    refine ⟨cert,log.symm,by rw [key];exact bound,?_,ret,?_,frame,stat,live,stack,mem⟩
    · unfold signatureLog;rw [← log];exact run
    · unfold signatureLog;rw [← log];exact early
  rw [key] at mem
  exact ⟨t,.call .signature (signaturePresent _) (congrArg some pc) jump witness unique,
    ret.trans back,stat,live,stack,frame,mem⟩

end Quic.OnClientHello.X86_64
