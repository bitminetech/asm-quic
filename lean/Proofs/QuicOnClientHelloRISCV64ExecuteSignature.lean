import Expected.QuicOnClientHelloRISCV64OctetDecoder
import Expected.QuicOnClientHelloRISCV64Protocol
import Expected.QuicOnClientHelloRISCV64Signature
import Proofs.QuicSigalgsOkRISCV64Baseline
import Proofs.QuicOnClientHelloSignature
import Proofs.QuicOnClientHelloRISCV64MatchReady

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.SigalgsOk (Access)
open Quic.RISCV64.WordRAM

def signatureLog (b : Buffers) (payload : Wire) :=
  Quic.SigalgsOk.RISCV64.trace (signaturePublic .linuxRV b payload)

theorem signatureBound (b : Buffers) (payload : Wire) :
    (signatureLog b payload).length ≤ 32 + 16 * payload.length :=
  Nat.le_trans (Quic.SigalgsOk.RISCV64.traceBound (signaturePublic .linuxRV b payload) rfl)
    (by simp only [signaturePublic];omega)

theorem executeSignature (e : Loaded l a) (rest : Children RAMMachine) (payload : Wire)
    (cert : Quic.SigalgsOk.RISCV64.Loaded (a.calls (signatureSite .linuxRV)) (signatureState a s))
    (key : Quic.SigalgsOk.RISCV64.key (a.calls (signatureSite .linuxRV)) (signatureState a s) =
      (signaturePublic .linuxRV a.b payload)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a (protocolChildren a (signatureChildren a rest))))
      [.nested .signature (.inr (.inr (.inr (.inl (signatureLog a.b payload)))))] s t ∧
      t.regs.get? .PC = some (plus a.b.entry (signatureResume .linuxRV)) ∧
      ControlsAgree s t ∧ RetainsRegs s t ∧
      t.mem = (patchWord s (a.physical (slot .linuxRV a.b 8)) (SigalgsOk.reference payload).2).mem := by
  have base := signatureBase e.located
  have back := (signatureAddresses e.located e.link e.incoming.1).2
  have log := congrArg Quic.SigalgsOk.RISCV64.trace key
  have bound := signatureBound a.b payload
  obtain ⟨u,⟨⟨t,eq,run,ret⟩,early⟩,_,stat,frame,mem,kept⟩ := Quic.SigalgsOk.RISCV64.modelExec cert
  subst u
  have pc : s.regs.get? .PC = some (a.b.child .signature) := by rw [base];exact cert.atPC
  have ra : s.regs.get? .x1 = some (SigalgsOk.callReturn (a.calls (signatureSite .linuxRV))) := cert.atLink
  have jump : signatureReturn a s t := ⟨_,ra,_,run,ret,early⟩
  have unique : ∀ v, signatureReturn a s v → t = v := by
    rintro v ⟨dest,link,_,steps,exit,away⟩
    cases Option.some.inj (ra.symm.trans link)
    exact (Quic.SigalgsOk.RISCV64.Executes.unique run steps ret exit early away).2
  have witness : signatureWitness a s t (signatureLog a.b payload) := by
    refine ⟨cert,log.symm,by rw [key];exact bound,?_,ret,?_,frame,stat,mem⟩
    · unfold signatureLog;rw [← log];exact run
    · unfold signatureLog;rw [← log];exact early
  rw [key] at mem
  exact ⟨_,.call .signature (signaturePresent _) pc jump witness unique,
    ret.trans (congrArg some back),frame.1,kept,mem⟩

end Quic.OnClientHello.RISCV64
