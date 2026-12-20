import Expected.QuicOnClientHelloRISCV64OctetDecoder
import Expected.QuicOnClientHelloRISCV64Protocol
import Proofs.QuicAlpnLibp2pRISCV64Baseline
import Proofs.QuicOnClientHelloProtocol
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
open Quic.AlpnLibp2p (Access)
open Quic.RISCV64.WordRAM

def alpnLog (b : Buffers) (payload : Wire) :=
  Quic.AlpnLibp2p.RISCV64.trace (protocolPublic .linuxRV b payload)

theorem protocolBound (b : Buffers) (payload : Wire) :
    (alpnLog b payload).length ≤ 32 + 16 * payload.length :=
  Nat.le_trans (Quic.AlpnLibp2p.RISCV64.traceBound (protocolPublic .linuxRV b payload) rfl)
    (by simp only [protocolPublic];omega)

theorem executeProtocol (e : Loaded l a) (rest : Children RAMMachine) (payload : Wire)
    (cert : Quic.AlpnLibp2p.RISCV64.Loaded (a.calls (protocolSite .linuxRV)) (protocolState a s))
    (key : Quic.AlpnLibp2p.RISCV64.key (a.calls (protocolSite .linuxRV)) (protocolState a s) =
      (protocolPublic .linuxRV a.b payload)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a (protocolChildren a rest)))
      [.nested .alpn (.inr (.inr (.inl (alpnLog a.b payload))))] s t ∧
      t.regs.get? .PC = some (plus a.b.entry (protocolResume .linuxRV)) ∧
      ControlsAgree s t ∧ RetainsRegs s t ∧
      t.mem = (patchWord s (a.physical (slot .linuxRV a.b 8)) (AlpnLibp2p.reference payload).2).mem := by
  have base := protocolBase e.located
  have back := (protocolAddresses e.located e.link e.incoming.1).2
  have log := congrArg Quic.AlpnLibp2p.RISCV64.trace key
  have bound := protocolBound a.b payload
  obtain ⟨u,run,done⟩ := Quic.AlpnLibp2p.RISCV64.modelExec _ _ cert
  have pc : s.regs.get? .PC = some (a.b.child .alpn) := by rw [base];exact cert.pc
  have ra : s.regs.get? .x1 = some (AlpnLibp2p.callReturn (a.calls (protocolSite .linuxRV))) := cert.link
  have state : protocolState a u.cpu = u := by
    obtain ⟨cpu,physical,executable,readable,footprint⟩ := u
    have eq := done.frame.2.2
    simp only [protocolState,Quic.AlpnLibp2p.RISCV64.State.mk.injEq] at eq
    simp only [protocolState,Quic.AlpnLibp2p.RISCV64.State.mk.injEq,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2,and_self]
  have jump : protocolReturn a s u.cpu := by
    rw [protocolReturn,base];exact ⟨_,ra,_,u,run,rfl⟩
  have unique : ∀ v, protocolReturn a s v → u.cpu = v := by
    rintro v ⟨dest,link,_,t,steps,eq⟩
    cases Option.some.inj (ra.symm.trans link)
    rw [base] at steps
    exact (congrArg Quic.AlpnLibp2p.RISCV64.State.cpu (Quic.AlpnLibp2p.RISCV64.deterministic run steps).1).trans eq
  have witness : protocolWitness a s u.cpu (alpnLog a.b payload) := by
    refine ⟨cert,log.symm,by rw [key];exact bound,?_,?_,done.status,done.memory⟩
    · unfold alpnLog;rw [state,← log];exact run
    · rw [state];exact done.frame
  have store := done.memory
  rw [key] at store
  exact ⟨_,.call .alpn (protocolPresent _) pc jump witness unique,
    done.returnPC.trans (congrArg some back),done.frame.1,done.kept,store⟩

end Quic.OnClientHello.RISCV64
