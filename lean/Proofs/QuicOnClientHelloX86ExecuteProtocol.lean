import Expected.QuicOnClientHelloX86OctetDecoder
import Expected.QuicOnClientHelloX86Protocol
import Proofs.QuicAlpnLibp2pX86_64Baseline
import Proofs.QuicOnClientHelloProtocol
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
open Quic.AlpnLibp2p (Access)

def alpnLog (p : Profile) (b : Buffers) (payload : Wire) :=
  Quic.AlpnLibp2p.X86_64.trace (protocolPublic p b payload)

theorem protocolBound (b : Buffers) (p : Profile) (payload : Wire) :
    (alpnLog p b payload).length ≤ 32 + 16 * payload.length :=
  Nat.le_trans (Quic.AlpnLibp2p.X86_64.traceBound (protocolPublic p b payload) rfl)
    (by simp only [protocolPublic];omega)

private theorem protocolExec (d : Load os.profile) (h : ProtocolEntry os d s) :
    ∃ t, Quic.AlpnLibp2p.X86_64.Executes d.actualEntry
      (Quic.AlpnLibp2p.X86_64.trace (protocolKey os d s)) s t ∧
      t.rip = AlpnLibp2p.callReturn d ∧
      (∀ e ∈ Quic.AlpnLibp2p.X86_64.trace (protocolKey os d s), e.pc ≠ AlpnLibp2p.callReturn d) ∧
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      Quic.AlpnLibp2p.X86_64.Frame s t ∧
      t.mem = s.mem.writeSize .q (protocolKey os d s).output
        (AlpnLibp2p.reference (protocolKey os d s).bytes).2 := by
  cases os
  · obtain ⟨t,run,stat,live,stack,frame,store⟩ := Quic.AlpnLibp2p.X86_64.modelExec .linux d s h
    exact ⟨t,run.1,run.2.1,run.2.2,stat,live,stack,frame,store⟩
  · obtain ⟨t,run,stat,live,stack,frame,store⟩ := Quic.AlpnLibp2p.X86_64.modelExec .macos d s h
    exact ⟨t,run.1,run.2.1,run.2.2,stat,live,stack,frame,store⟩
  · obtain ⟨t,run,stat,live,stack,frame,store⟩ := Quic.AlpnLibp2p.X86_64.modelExec .windows d s h
    exact ⟨t,run.1,run.2.1,run.2.2,stat,live,stack,frame,store⟩

theorem executeProtocol (e : Loaded l a) (rest : Children Cpu) (payload : Wire)
    (cert : ProtocolEntry os (a.calls (protocolSite os.profile)) s)
    (key : protocolKey os (a.calls (protocolSite os.profile)) s =
      (protocolPublic os.profile a.b payload)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a (protocolChildren a rest)))
      [.nested .alpn (.inr (.inr (.inl (alpnLog os.profile a.b payload))))] s t ∧
      t.rip = plus a.b.entry (protocolResume os.profile) ∧
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      Quic.AlpnLibp2p.X86_64.Frame s t ∧
      t.mem = s.mem.writeSize .q (slot os.profile a.b 8) (AlpnLibp2p.reference payload).2 := by
  have base := protocolBase e.located
  have back := (protocolAddresses e.located e.link e.incoming.1).2
  have log := congrArg Quic.AlpnLibp2p.X86_64.trace key
  have bound := protocolBound a.b os.profile payload
  have pc : s.rip = a.b.child .alpn := by rw [base];cases os <;> exact cert.pc
  have ra : s.mem.readSize .q s.regs.rsp = AlpnLibp2p.callReturn (a.calls (protocolSite os.profile)) := by
    cases os <;> exact cert.returnWord
  obtain ⟨t,run,ret,early,stat,live,stack,frame,mem⟩ := protocolExec _ cert
  have jump : protocolReturn a s t := by
    unfold protocolReturn;rw [base,ra];exact ⟨_,run,ret,early⟩
  have unique : ∀ v, protocolReturn a s v → t = v := by
    unfold protocolReturn;rw [base,ra]
    rintro v ⟨_,steps,exit,away⟩
    exact (Quic.AlpnLibp2p.X86_64.uniqueReturn run steps ret exit early away).1
  have witness : protocolWitness a s t (alpnLog os.profile a.b payload) := by
    refine ⟨cert,log.symm,by rw [key];exact bound,?_,ret,?_,frame,stat,live,stack,mem⟩
    · unfold alpnLog;rw [← log];exact run
    · unfold alpnLog;rw [← log];exact early
  rw [key] at mem
  exact ⟨t,.call .alpn (protocolPresent _) (congrArg some pc) jump witness unique,
    ret.trans back,stat,live,stack,frame,mem⟩

end Quic.OnClientHello.X86_64
