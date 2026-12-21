import Proofs.QuicFrameAckRISCV64Setup
import Proofs.QuicFrameAckDecoderResult
import Expected.QuicV3RISCV64

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {a : Invocation} {l : Load .linuxRV} {s : RAMMachine} {j : TripleSite} {i : Nat}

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

structure DecoderReady (a : Invocation) (s : RAMMachine) (j : TripleSite) (i : Nat) : Prop where
  frame : CallFrame a s
  ordered : i ≤ a.b.stop
  first : wordAt (bytes a s) (j.args .linuxRV a.b i).bounds = BitVec.ofNat 64 i
  stop : wordAt (bytes a s) ((j.args .linuxRV a.b i).bounds+8) = BitVec.ofNat 64 a.b.stop
  pc : s.regs.get? .PC = some (a.b.child .triple)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  packet : HasWord s 10 a.b.packet
  bounds : HasWord s 11 (j.args .linuxRV a.b i).bounds
  output : HasWord s 12 (j.args .linuxRV a.b i).output
  link : HasWord s 1 (j.args .linuxRV a.b i).ret

def decoderGuest (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i) :
    V3.RVBody.Guest :=
  ⟨j.data e.located e.link e.incoming.1 e.geometry d.code h.ordered,s,a.physical,decoderFoot a j⟩

theorem decoderPreserved (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i)
    {u : RAMMachine} (q : V3.RVBody.stable (decoderGuest e d h) u) : Preserved a u := by
  have base := h.frame.platform
  refine ⟨fun r no => (base.regs r no).trans (q.1 r ?_),
    fun n hi => (base.ram n hi).trans (q.2 n (.inl hi))⟩
  intro yes
  simp only [V3.RVBody.scratch,List.mem_cons,List.not_mem_nil,or_false] at yes
  rcases yes with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact no (by simp [platformReg,volatileReg,ScratchRegister])

theorem decoderLoaded (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i) :
    V3.Loaded (j.data e.located e.link e.incoming.1 e.geometry d.code h.ordered)
      (mappedRead a.physical s) (fun v => mappedBytes (mapping a s) v 8) := by
  have g := e.geometry
  have valid := j.boundsValid g i
  have right := inside_offset valid (d := 8) (w := 8) (by change 8+8 ≤ 16;decide) (by decide)
  have fit : (j.args .linuxRV a.b i).bounds.toNat+8 ≤ 2^64 := by
    change (j.args .linuxRV a.b i).bounds.toNat+16 ≤ 2^64 at valid
    omega
  refine ⟨j.sourceHolds i ?_,?_,(mappedWord (a := a) (s := s) fit rfl).trans h.first,
    (mappedWord (a := a) (s := s) (subvalid valid right) rfl).trans h.stop⟩
  · intro n hn
    have hit := inside_offset g.code (d := n) (w := 1) hn (by decide)
    have same := h.frame.ram _ (e.protectedCode (a.b.entry + BitVec.ofNat 64 n)
      (.inl (submem hit (by simp [Region.Contains,Buffers.code]))))
    unfold mappedRead
    rw [← same]
    exact e.wrapper n hn
  · intro n hn
    have hit := inside_offset d.code.valid (d := n) (w := 1) hn (by decide)
    have same := h.frame.ram _ (d.fixed (a.b.child .triple + BitVec.ofNat 64 n)
      (submem hit (by simp [Region.Contains,tripleCode])))
    unfold mappedRead
    erw [← same]
    exact d.text n hn

end Quic.FrameAck.RISCV64
