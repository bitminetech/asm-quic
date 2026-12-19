import Expected.QuicAckFrameRISCV64Children
import Proofs.QuicAckFrameRISCV64Bytes
import Proofs.QuicAckFrameStage
import Proofs.QuicAckFrameRoute
import Proofs.QuicVputRISCV64Baseline

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}

theorem Loaded.bound (e : Loaded l a) : Bound l a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

structure Prepared (a : Invocation) (k : Fin 6) (v : Varint) (s : RAMMachine) : Prop where
  framed : CallFrame a s
  staged : Staged .linuxRV a.b (bytes a s) v

  pc : s.regs.get? .PC = some (a.b.child .put)
  sp : s.regs.get? .x2 = some (a.b.childSP .linuxRV)
  arg : s.regs.get? .x10 = some (a.b.work .linuxRV)
  cap : s.regs.get? .x11 = some (a.b.cap .linuxRV)
  out : s.regs.get? .x12 = some (a.b.out .linuxRV)
  link : s.regs.get? .x1 = some (continuation (a.calls k))


open Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subinside)
variable {status : BitVec 64} {mode : SATPMode}

theorem Prepared.data (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    Vput.RISCV64.value (putContext a z s status mode) = number v ∧
    Vput.RISCV64.available (putContext a z s status mode) = 8 := by
  exact ⟨(mappedWord (a := a) (s := s) e.geometry.valueCell.fit rfl).trans h.staged.value,
    (mappedWord (a := a) (s := s) e.geometry.capCell.fit rfl).trans h.staged.available⟩

theorem Prepared.image (h : Prepared a k v s) (e : Loaded l a) :
    readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
  intro i hi
  have area : (a.b.code .linuxRV).Contains (a.b.entry + BitVec.ofNat 64 i) :=
    offset_in e.geometry.code (a := a.b.entry) (w := (fetchImage .linuxRV).length)
      (by simp [HeapAlloc.Registered.inside,Buffers.code]) hi
  have fixed := h.framed.ram _ (e.protectedCode _ (.inl area))
  rw [← e.wrapper i hi]
  unfold mappedRead
  rw [fixed]

theorem Prepared.target (h : Prepared a k v s) :
    reg s .x1 = continuation (a.calls k) := by simp [reg,h.link]

theorem Prepared.aligned (h : Prepared a k v s) (e : Loaded l a) :
    Sail.BitVec.access (reg s .x1) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  rw [h.target,(e.bound.resume e.geometry k).2]
  have all : ∀ i : Fin 6, putOffset .linuxRV i % 2 = 0 := by decide +kernel
  have := all k
  have := e.aligned
  simp only [Profile.callLength]
  omega

theorem Environment.wire (z : Environment a) (i : Nat) (hi : i < 8) :
    a.physical (Vput.wireAddress (a.b.out .linuxRV) i) =
      Vput.wireAddress (a.physical (a.b.out .linuxRV)) i :=
  z.contiguous (8 + i) (by omega)

theorem Prepared.granted (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    ∃ status mode, Vput.RISCV64.LoadedEntry (a.calls k) (putContext a z s status mode) := by
  have g := e.geometry
  have pf := h.framed.platform
  obtain ⟨status,mode,sr,mp,trans⟩ := e.translation s pf.regs
  obtain ⟨misa,supervisor,machine,user,_⟩ := e.live _ pf
  obtain ⟨linked,span⟩ := e.bound.linked g k (h.image e)
  have apart : (putCode a.b).Disjoint ⟨a.b.out .linuxRV,16⟩ :=
    fun x hit out => z.stack x (submem (Geometry.inStack g.outArea) out) hit
  have out : inside (putCode a.b) (a.b.child .put) 82 := by simp [putCode,inside]
  have value := g.valueCell
  have cap := g.capCell
  have readArg : canRead a.b (a.b.work .linuxRV) 8 :=
    ⟨by decide,value.aligned,.inr (.inr (.inr value.read))⟩
  have readCap : canRead a.b (a.b.cap .linuxRV) 8 :=
    ⟨by decide,cap.aligned,.inr (.inr (.inr cap.read))⟩
  refine ⟨status,mode,?_,(e.bound.child k).symm,rfl,z.aligned,z.valid,apart,?_,?_,h.target,
    subvalid g.code span,g.outCode span⟩
  · refine ⟨z.stable _ pf,z.word _ pf,
      fun i hi => ⟨.inl ⟨i,hi,.inl ⟨rfl,.inl rfl⟩⟩,.inl ⟨i,hi,.inl ⟨rfl,.inr rfl⟩⟩,
        .inl ⟨i,hi,.inr ⟨rfl,rfl⟩⟩⟩,
      ⟨.inl rfl,rfl⟩,⟨.inr rfl,rfl⟩,
      h.pc,h.arg,h.cap,h.out,?_,h.sp,?_,h.aligned e,g.child_aligned,
      value.aligned,cap.aligned,g.outCell.aligned,value.fit,cap.fit,g.outValid,
      subvalid z.valid out,z.physicalValid,g.valueApart,g.capApart,
      fun x hit => apart x (submem out hit),?_,?_,misa,supervisor,machine,user,sr,mp,trans,
      (e.reads s pf _ _ readArg).2.2.1,(e.reads s pf _ _ readCap).2.2.1,
      z.read s pf _ (.inl rfl),z.read s pf _ (.inr rfl),?_,?_,z.fetch _ pf⟩
    · change s.regs.get? .x1 = some (reg s .x1)
      rw [h.target,h.link]
    · change (a.b.child .put).toNat % 2 = 0
      have := z.aligned
      omega
    · intro i hi
      dsimp only [putContext]
      rw [← z.contiguous i hi]
      exact z.reserve i hi
    · change (Vput.RISCV64.value (putContext a z s status mode)).toNat < _
      rw [(h.data e z).1,numberNat]
      exact v.isLt
    · exact e.words _ pf _ ⟨by decide,g.outCell.aligned,.inr (.inr g.outCell.write)⟩
    · intro i hi
      change OrdinaryByteWrite s (Vput.wireAddress (a.b.out .linuxRV) i)
        (Vput.wireAddress (a.physical (a.b.out .linuxRV)) i)
      rw [← z.wire i hi]
      exact e.byteStores _ pf _ ⟨by decide,Nat.mod_one _,.inr (.inr (subinside g.outArea
        (inside_offset g.outValid (d := 8 + i) (w := 1) (by change 8 + i+1 ≤ 16; omega) (by decide))))⟩
  · change Vput.Registered.LinkedCall .linuxRV (a.calls k)
      (fun v => (mappedBytes (mapping a s) v 1).setWidth 8)
    simpa only [mappedBytes,BitVec.setWidth_eq,mapping] using linked
  · exact .inr ⟨rfl,span⟩

end Quic.AckFrame.RISCV64
