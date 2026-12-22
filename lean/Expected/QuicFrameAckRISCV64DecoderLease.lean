import Expected.QuicFrameAckDecoderResult
import Expected.QuicFrameAckRISCV64Setup
import Expected.QuicV3RISCV64

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {a : Invocation} {s : RAMMachine} {j : TripleSite} {i : Nat}

def decoderMap (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s,(decoderLoan .linuxRV a.b).executable,Readable .linuxRV a.b⟩

/-- During V3, the two cursor words are private to the decoder. On the ECN path
    the caller has just written them on its own stack. -/
def decoderFoot (a : Invocation) (j : TripleSite) (n : Nat) : Prop :=
  a.footprint n ∨ ∃ v, (j.args .linuxRV a.b 0).header.Contains v ∧ (a.physical v).toNat = n

def Preserved (a : Invocation) (s : RAMMachine) :=
  (∀ r, ¬ platformReg r → a.initial.regs.get? r = s.regs.get? r) ∧
  ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?

structure DecoderLease (a : Invocation) : Prop where
  code : TripleCode .linuxRV a.b
  text : readsImage (mappedRead a.physical a.initial) (a.b.child .triple) (V3.Linked.text .linuxRV)
  fixed : ∀ v, (tripleCode .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  controls : ∀ s, Preserved a s →
    s.regs.get? .misa = some 0x800000000014112d#64 ∧
    s.regs.get? .senvcfg = some 0#64 ∧ s.regs.get? .menvcfg = some 0#64 ∧
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetch : ∀ s, Preserved a s → ∀ off ∈ V3.Linked.offsets .linuxRV,
    InitialFetchGranules (decoderMap a s) s (atByte (a.b.child .triple) off)
      (V3.RVBody.halfword off) (V3.RVBody.halfword (off+2))
  read : ∀ s u j, PlatformFrame a s → Preserved a u →
    (∀ n, decoderFoot a j n → s.mem[n]? = u.mem[n]?) →
    ∀ v n, canRead a.b v n →
    (inside a.b.input v n ∨ inside (j.args .linuxRV a.b 0).header v n) →
    OrdinaryRead (decoderMap a u) u v n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run u = .ok (.Virtaddr v) u ∧
    (split_on_page_boundary v n).run u = .ok (n, 0) u
  store : ∀ u, Preserved a u → ∀ v, canWrite a.b v 8 → OrdinaryWordWrite u v (a.physical v)

end Quic.FrameAck.RISCV64
