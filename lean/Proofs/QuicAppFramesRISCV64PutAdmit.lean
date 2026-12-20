import Proofs.QuicAppFramesPutArea
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64PutRun

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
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

open Quic.TPRead.Registered (readsImage)
open Quic.Put24.Contract (Profile)
variable {k : Field}

theorem Loaded.bound (e : Loaded l a) : Bound l a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

structure AtPut (a : Invocation) (k : Field) (s : RAMMachine) : Prop where
  framed : CallFrame a s
  value : Quic.StreamFree.Registered.wordAt (bytes a s) (Field.input .linuxRV a.b) = (k.number a.b.q).toBitVec
  available : Quic.StreamFree.Registered.wordAt (bytes a s) (Field.cap .linuxRV a.b) = 8

  pc : s.regs.get? .PC = some (a.b.child .varint)
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  arg : s.regs.get? .x10 = some (Field.input .linuxRV a.b)
  cap : s.regs.get? .x11 = some (Field.cap .linuxRV a.b)
  out : s.regs.get? .x12 = some (Field.out .linuxRV a.b)
  link : s.regs.get? .x1 = some (continuation (a.calls (k.site .linuxRV)))


open Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subinside)
variable {status : BitVec 64} {mode : SATPMode}

theorem AtPut.data (h : AtPut a k s) (e : Loaded l a) (z : PutImage a) :
    Vput.RISCV64.value (putContext k a z s status mode) = (k.number a.b.q).toBitVec ∧
    Vput.RISCV64.available (putContext k a z s status mode) = 8 := by
  exact ⟨(mappedWord (a := a) (s := s) (Field.inputValid e.geometry) rfl).trans
      h.value,
    (mappedWord (a := a) (s := s) (Field.capValid e.geometry) rfl).trans h.available⟩

theorem AtPut.image (h : AtPut a k s) (e : Loaded l a) :
    readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
  intro i hi
  have area : (a.b.code .linuxRV).Contains (a.b.entry + BitVec.ofNat 64 i) :=
    offset_in e.geometry.code (a := a.b.entry) (w := (fetchImage .linuxRV).length)
      (by simp [HeapAlloc.Registered.inside,Buffers.code]) hi
  have fixed := h.framed.ram _ (e.protectedCode _ (.inl area))
  rw [← e.wrapper i hi]
  unfold mappedRead
  rw [fixed]

theorem AtPut.target (h : AtPut a k s) :
    reg s .x1 = continuation (a.calls (k.site .linuxRV)) := by simp [reg,h.link]

theorem AtPut.aligned (h : AtPut a k s) (e : Loaded l a) :
    Sail.BitVec.access (reg s .x1) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  rw [h.target,(e.bound.resume e.geometry k).2]
  have even : putOffset .linuxRV k % 2 = 0 := by cases k <;> decide +kernel
  have := e.aligned
  simp only [Profile.callLength]
  omega

theorem PutImage.wire (z : PutImage a) (k : Field) (i : Nat) (hi : i < 8) :
    a.physical (Vput.wireAddress (Field.out .linuxRV a.b) i) =
      Vput.wireAddress (a.physical (Field.out .linuxRV a.b)) i :=
  z.contiguous k (8 + i) (by omega)

theorem AtPut.granted (h : AtPut a k s) (e : Loaded l a) (z : PutImage a) :
    ∃ status mode, Vput.RISCV64.LoadedEntry (a.calls (k.site .linuxRV)) (putContext k a z s status mode) := by
  have g := e.geometry
  have pf := h.framed.platform
  obtain ⟨status,mode,sr,mp,trans⟩ := e.translation s pf.regs
  obtain ⟨misa,supervisor,machine,user,_⟩ := e.live _ pf
  obtain ⟨linked,span⟩ := e.bound.linked g k (h.image e)
  have apart : (putCode a.b).Disjoint ⟨Field.out .linuxRV a.b,16⟩ :=
    fun x hit out => z.stack x (submem (Field.outStack g) out) hit
  have out : inside (putCode a.b) (a.b.child .varint) 82 := by simp [putCode,inside]
  have readArg : canRead a.b (Field.input .linuxRV a.b) 8 :=
    ⟨by decide,Field.inputAlign g,Field.inputRead g⟩
  have readCap : canRead a.b (Field.cap .linuxRV a.b) 8 :=
    ⟨by decide,Field.capAlign g,Field.capacityRead g⟩
  refine ⟨status,mode,?_,(e.bound.child k).symm,rfl,z.aligned,z.valid,apart,?_,?_,h.target,
    subvalid g.code span,Field.outCode g span⟩
  · refine ⟨z.stable k _ pf,z.word k _ pf,
      fun i hi => ⟨.inl ⟨i,hi,.inl ⟨rfl,.inl rfl⟩⟩,.inl ⟨i,hi,.inl ⟨rfl,.inr rfl⟩⟩,
        .inl ⟨i,hi,.inr ⟨rfl,rfl⟩⟩⟩,
      ⟨.inl rfl,rfl⟩,⟨.inr rfl,rfl⟩,
      h.pc,h.arg,h.cap,h.out,?_,h.sp,?_,h.aligned e,g.nested_aligned,
      Field.inputAlign g,Field.capAlign g,(Field.outAlign g),Field.inputValid g,Field.capValid g,(Field.outValid g),
      subvalid z.valid out,z.physicalValid k,(Field.inputApart g),(Field.capApart g),
      fun x hit => apart x (submem out hit),?_,?_,misa,supervisor,machine,user,sr,mp,trans,
      (e.reads s pf _ _ readArg).2.2.1,(e.reads s pf _ _ readCap).2.2.1,
      z.read k s pf _ (.inl rfl),z.read k s pf _ (.inr rfl),?_,?_,z.fetch _ pf⟩
    · change s.regs.get? .x1 = some (reg s .x1)
      rw [h.target,h.link]
    · change (a.b.child .varint).toNat % 2 = 0
      have := z.aligned
      omega
    · intro i hi
      dsimp only [putContext]
      rw [← z.contiguous k i hi]
      exact z.reserve k i hi
    · change (Vput.RISCV64.value (putContext k a z s status mode)).toNat < _
      rw [(h.data e z).1]
      exact k.bound _
    · exact e.words _ pf _ ⟨by decide,(Field.outAlign g),Field.firstWrite g⟩
    · intro i hi
      change OrdinaryByteWrite s (Vput.wireAddress (Field.out .linuxRV a.b) i)
        (Vput.wireAddress (a.physical (Field.out .linuxRV a.b)) i)
      rw [← z.wire k i hi]
      exact e.byteStores _ pf _ ⟨by decide,Nat.mod_one _,.inr (.inr (.inr (.inr (subinside (Field.outArea g)
        (inside_offset (Field.outValid g) (d := 8 + i) (w := 1) (by change 8 + i+1 ≤ 16; omega) (by decide))))))⟩
  · change Vput.Registered.LinkedCall .linuxRV (a.calls (k.site .linuxRV))
      (fun v => (mappedBytes (mapping a s) v 1).setWidth 8)
    simpa only [mappedBytes,BitVec.setWidth_eq,mapping] using linked
  · exact .inr ⟨rfl,span⟩

end Quic.AppFrames.RISCV64
