import Proofs.QuicStreamAckedARM64Extra
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

theorem Packed.stateWrite {m u : Memory} {r : Interval} {v : Address}
    (h : Packed p m r v) (g : Geometry os.profile p) (w : MemoryFrame p.ram.Contains m u) :
    Packed p u r v := by
  have same (i : Nat) (fit : i+8 ≤ 96) : u.read64 (slot p i) = m.read64 (slot p i) := by
    apply w.read64
    intro j hj hit
    apply g.stateApart _ hit
    exact offset_in g.stackValid (g.stack_read (frameScope g i 8 fit (by decide))) hj
  exact ⟨(same 64 (by decide)).trans h.start,(same 72 (by decide)).trans h.stop,
    (same 80 (by decide)).trans h.last⟩

theorem wrapper_bytes (e : Loaded l a)  {d : Children l} (env : InsertEnv a d)
    {m : Memory} (w : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem m) :
    ∀ i (hi : i < (image os.profile).length),
      bytes m ((buffers a).entry.toNat + i) = (image os.profile)[i] := by
  intro i hi
  have g := e.geometry
  let p := buffers a
  let v := p.entry + BitVec.ofNat 64 i
  have fit : i + 1 ≤ (p.code os.profile).size := hi
  have eq : v.toNat = p.entry.toNat + i := offset_nat g.codeValid fit (by decide : 0 < 1)
  have area : (p.code os.profile).Contains v := by
    change p.entry.toNat ≤ v.toNat ∧ v.toNat < p.entry.toNat + (image os.profile).length
    omega
  have orig : readsImage a.initial.mem.read8 p.entry (image os.profile) := by
    exact env.wrapper
  have byte := orig i hi
  change bytes m (p.entry.toNat + i) = _
  rw [← eq,bytes_address,w.outside _ (g.protect_code area)]
  exact UInt8.toBitVec_inj.mp byte

end Quic.StreamAcked.ARM64
