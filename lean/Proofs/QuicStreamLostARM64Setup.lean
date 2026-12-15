import Proofs.QuicStreamLostARM64Packet
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

structure Launched (c : Call os) (s : State) : Prop where
  ready : Ready c c.d.marked s
  pc : s.pc = c.d.b.target
  link : reg s 30 = c.d.b.resume os.profile
  list : reg s 0 = c.d.b.state+128
  input : reg s 1 = c.d.b.arg os.profile
  args : RequestOK c s

theorem launch (h : At c c.d.marked 23 s) (g : Clipped c s) :
    ∃ t, Launched c t ∧ Route c s (invokeEvents c.d.key) t := by
  obtain ⟨a,ha⟩ := listAt h g.state
  obtain ⟨b,hb⟩ := pairAt ha g.first g.stop
  obtain ⟨e,he⟩ := fourAt hb
  obtain ⟨f,hf⟩ := spillAt (x := 4) 9 he (by decide) (by decide +kernel) (packet16 os) rfl
  obtain ⟨k,hk⟩ := addressAt (i := 96) 1 96 hf (by decide) (by decide +kernel) rfl rfl
  obtain ⟨v,hv⟩ := rangeCall hk
  have arg := argumentSlot c.d
  rw [show argumentOffset os.profile = 96 by cases os <;> rfl] at arg
  exact ⟨_,⟨hv,rfl,rfl,rfl,arg,packetOK c s⟩,a.cons (b.cons (e.cons (f.cons (k.cons v))))⟩

end Quic.StreamLoss.ARM64
