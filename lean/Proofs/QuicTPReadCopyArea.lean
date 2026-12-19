import Expected.QuicTPReadCopy
import Proofs.QuicTPReadTokenMask
import Proofs.QuicTPReadTokenWords

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Copy.Registered (EntryGeometry Public region)

def copyCountOffset (p : Profile) := stageOffset p - 16

def copyKey (p : Profile) (b : Buffers) (cur resume : Address) : Public :=
  ⟨b.child .copy,tokenBase p b,cur,cell p b (copyCountOffset p),b.stackBase p,resume,16⟩

variable {p : Profile} {b : Buffers} {cur last resume : Address} {v : Wire} {s t : Bytes}

theorem Geometry.copyArea (g : Geometry p b) (code : CopyCode p b resume)
    (seg : Segment b s cur last v) (sz : v.length = 16) (aligned : tokenMask p b cur = 0) :
    EntryGeometry p (copyKey p b cur resume) := by
  have arg : inside (b.stack p) (cell p b (copyCountOffset p)) 8 :=
    g.frameRead (by cases p <;> decide) (by decide)
  have stack : inside (b.stack p) (b.stackBase p) p.stack := by simp [inside,Buffers.stack]
  have src := seg.inside_input
  rw [sz] at src
  have dst := g.tokenWritable
  refine ⟨subvalid g.input src,subvalid g.scratch dst,subvalid g.stack arg,subvalid g.stack stack,
    code.valid,tokenAligned aligned,g.tokenAlign,
    g.cellAligned (d := copyCountOffset p) (by cases p <;> decide) (by cases p <;> decide),?_,?_,?_,?_⟩
  · intro x hit data
    exact (g.inputProtected (submem src data)).2 (submem dst hit)
  · intro x hit count
    have top := g.tokenPos
    have base := g.stage_nat
    have pos := g.cellPos (d := copyCountOffset p) (by cases p <;> decide)
    simp only [Region.Contains,copyKey,region] at hit count
    unfold copyCountOffset at *
    omega
  · intro x hit below
    have top := g.tokenPos
    have base := g.stage_nat
    have child := g.child_nat
    have sp := g.fp_nat
    have fit : frame p + p.stack ≤ b.sp.toNat := g.below
    simp only [Region.Contains,copyKey,region] at hit below
    omega
  · intro x hit other
    exact code.separate x (submem (Geometry.scratchStack p b) (submem dst hit)) other

theorem copyEffect {before after : Quic.Copy.ByteMemory} (g : Geometry p b)
    (seg : Segment b s cur last v) (sz : v.length = 16)
    (source : ∀ x : Address, before x = (s x.toNat).toBitVec)
    (dest : ∀ x : Address, after x = (t x.toNat).toBitVec)
    (copied : Quic.Copy.Copied before after (tokenBase p b) cur 16) :
    TokenChange p b s t ∧ tokenValue p b t = v := by
  have input : Stores before cur v := by
    intro i hi
    rw [source]
    exact congrArg UInt8.toBitVec (seg.atIndex hi).2
  have result := token_copy input sz (subvalid g.scratch g.tokenWritable) copied
  constructor
  · intro x away
    have miss : ¬ Quic.Copy.Inside (tokenBase p b) 16 x := away
    have eq := copied x
    rw [if_neg miss,source,dest] at eq
    exact congrArg UInt8.ofBitVec eq
  · apply tokenReadback g sz
    intro i hi
    exact (dest _).symm.trans (result i hi)

end Quic.TPRead.Registered
