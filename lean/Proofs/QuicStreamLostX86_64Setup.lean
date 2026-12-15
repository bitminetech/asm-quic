import Proofs.QuicStreamLostX86_64Packet
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

structure Launched (c : Call os) (s : Cpu) : Prop where
  view : View c c.d.marked 6 s
  pc : s.rip = c.d.b.target
  link : s.mem.readSize .q (frame c.d.b).base = c.d.b.resume os.profile
  list : s.regs.rdi = c.d.b.state+128
  input : s.regs.rsi = c.d.b.arg os.profile
  args : RequestOK c s
  live : s.ms = none
  sp : s.regs.rsp = (frame c.d.b).base
  ambient : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s

theorem launch (h : At c c.d.marked 76 s) (g : Clipped c s) :
    ∃ t, Launched c t ∧ Route c s (invokeEvents c.d.key) t := by
  obtain ⟨a,ha⟩ := listAt h g.state
  obtain ⟨b,hb⟩ := spillAt .r12 32 ha 24 (by decide) rfl rfl (packet0 os) g.first
  obtain ⟨e,he⟩ := spillAt .r13 40 hb 25 (by decide) rfl rfl (packet8 os) g.stop
  obtain ⟨f,hf⟩ := capAt he
  obtain ⟨k,hk⟩ := addressAt .rsi 32 hf 27 (by decide) rfl rfl rfl
  obtain ⟨v,hv,link⟩ := rangeCall hk
  have arg : Offset (fp c.d.b) 32 = c.d.b.arg os.profile := by
    unfold Buffers.arg fp Offset
    rw [profileStack];simp;bv_omega
  exact ⟨_,⟨hv,rfl,link,rfl,arg,packetOK c s,h.1.live,rfl,h.1.ambient⟩,
    a.cons (b.cons (e.cons (f.cons (k.cons v))))⟩

end Quic.StreamLoss.X86_64
