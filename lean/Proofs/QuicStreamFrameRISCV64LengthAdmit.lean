import Proofs.QuicStreamFrameLength
import Expected.QuicStreamFrameRISCV64LengthCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Plan

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

open Quic.Put24.Contract (Profile)
open Quic.Baseline (Region)
open Quic.Vput2.RISCV64Entry (Context)
open Quic.StreamFree.Registered (wordAt)

structure AtLength (a : Invocation) (fit : representable a.b.q) (s : RAMMachine) : Prop where
  frame : CallFrame a s s
  bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a s) []
  value : wordAt (bytes a s) (localPtr .linuxRV a.b 40) = lengthValue a.b.q fit
  pc : s.regs.get? .PC = some (a.b.child .length)
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  arg : s.regs.get? .x10 = some (localPtr .linuxRV a.b 40)
  out : s.regs.get? .x11 = some (localPtr .linuxRV a.b 48)
  link : s.regs.get? .x1 = some (continuation (a.calls (lengthSite .linuxRV)))

variable {fit : representable a.b.q}

theorem AtLength.input (h : AtLength a fit s) (e : Loaded l a) :
    mappedBytes (mapping a s) (localPtr .linuxRV a.b 40) 8 = lengthValue a.b.q fit := by
  exact (mappedWord (lengthInput e.geometry) rfl).trans h.value

def lenOut (a : Invocation) := localPtr .linuxRV a.b 48

theorem lenStore (e : Loaded l a) (i : Nat) (hi : i < 8) :
    canWrite a.b (lenOut a + BitVec.ofNat 64 i) 1 :=
  ⟨by decide,Nat.mod_one _,.inr (.inr (.inr (subinside (lengthOutput e.geometry)
    (inside_offset (lengthValid e.geometry) (d := i) (w := 1) hi (by decide)))))⟩

theorem lenDistinct (e : Loaded l a) : a.physical (lenOut a) ≠ a.physical (lenOut a+1) := by
  intro eq
  have inject := e.writeInjective _ (lenOut a+1) _ (lenStore e 0 (by decide)) 0 (by decide)
    (by simpa using eq)
  simp at inject

structure LengthContext (a : Invocation) (s : RAMMachine) (c : Context) : Prop where
  state : c.state = s
  map : c.mapping = mapping a s
  arg : c.input = localPtr .linuxRV a.b 40
  out : c.output = lenOut a
  low : c.physical0 = a.physical c.output
  high : c.physical1 = a.physical (c.output+1)
  text : Vput2.RISCV64Entry.LoadedEntry (a.calls (lengthSite .linuxRV)) c (childSP .linuxRV a.b)

theorem AtLength.granted (h : AtLength a fit s) (e : Loaded l a) (z : LengthImage a) :
    ∃ c, LengthContext a s c := by
  have g := e.geometry
  have f := h.frame.platform
  obtain ⟨status,mode,sr,mp,trans⟩ := e.translation s f.regs
  obtain ⟨misa,supervisor,machine,user,_⟩ := e.live _ f
  let pc := a.b.child .length
  let ret := continuation (a.calls (lengthSite .linuxRV))
  have sep := lengthAway g z.stack
  have code : inside (lengthCode .linuxRV a.b) pc 22 := includes (by change 22 ≤ 24;decide)
  have ready : canRead a.b (localPtr .linuxRV a.b 40) 8 :=
    ⟨by decide,g.localAlign (off := 40) (by decide) (by decide),
      .inr (.inr (.inr (.inr (g.localInside (off := 40) (by decide) (by decide)))))⟩
  have lt := (lengthNext g e.bound).2
  have even : Sail.BitVec.access ret 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have := e.aligned
    unfold ret
    rw [lt];change (a.b.entry.toNat + (202+4))%2 = 0;omega
  have half (n : Nat) (small : n ≤ 20) (even : n%2 = 0) :
      Sail.BitVec.access (pc + BitVec.ofNat 64 n) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have addr : (pc+BitVec.ofNat 64 n).toNat = pc.toNat+n :=
      offset_nat z.valid (d := n) (w := 1) (by change n+1 ≤ 24;omega) (by decide)
    have align : pc.toNat%4 = 0 := z.aligned
    rw [addr];omega
  have low : ¬ z.protectedBytes (a.physical (lenOut a)).toNat := by
    simpa [lenOut] using z.reserve 0 (by decide)
  have write0 : OrdinaryByteWrite s (lenOut a) (a.physical (lenOut a)) := by
    simpa using e.byteStores _ f _ (lenStore e 0 (by decide))
  have fetch := z.fetch s f
  have entry : Vput2.RISCV64Entry.Entry (mapping a s) z.protectedBytes (lengthScope a.b)
      s pc (localPtr .linuxRV a.b 40) (lenOut a) (a.physical (lenOut a))
      (a.physical (lenOut a+1)) ret 0x5693 0x0013 status mode := by
    refine ⟨z.stable s f,fun v hv =>
      ⟨⟨v,hv,.inl ⟨rfl,.inl rfl⟩⟩,⟨v,hv,.inl ⟨rfl,.inr rfl⟩⟩,⟨v,hv,.inr ⟨rfl,rfl⟩⟩⟩,
      ⟨rfl,rfl⟩,h.pc,h.arg,h.out,h.link,even,
      g.localAlign (off := 40) (by decide) (by decide),g.localAlign (off := 48) (by decide) (by decide),
      lengthInput g,lengthValid g,subvalid z.valid code,lengthApart g,
      fun v hit => sep v (submem code hit),?_,lenDistinct e,low,z.reserve 1 (by decide),
      misa,supervisor,machine,user,sr,mp,trans,(e.reads s f _ _ ready).2.2.1,z.read s f,?_,
      e.byteStores _ f _ (lenStore e 1 (by decide)),?_,
      half 2 (by decide) (by decide),half 6 (by decide) (by decide),
      half 10 (by decide) (by decide),half 14 (by decide) (by decide),
      half 18 (by decide) (by decide),half 20 (by decide) (by decide),
      fetch.fetch0,fetch.fetch2,fetch.fetch6,fetch.fetch10,fetch.fetch14,fetch.fetch18,fetch.fetch20⟩
    · rw [h.input e];exact lengthBound _ _
    · change OrdinaryByteWrite s (lenOut a+0) (a.physical (lenOut a))
      simpa using write0
    · simpa using half 0 (by decide) (by decide)
  let c : Context := ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,entry⟩
  exact ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,(lengthTarget e.located).symm,z.aligned,rfl,
    subvalid g.code (lengthSpan g e.bound),h.sp,g.nested_aligned,z.valid,sep,rfl,rfl⟩

end Quic.StreamFrame.RISCV64
