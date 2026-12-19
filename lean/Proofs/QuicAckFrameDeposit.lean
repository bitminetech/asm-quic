import Proofs.QuicAckFrameWords
import Proofs.QuicAckFrameServed
import Proofs.QuicAckFrameScope
import Proofs.QuicAckFrameRoute

namespace Quic.AckFrame.Registered
open Quic.Baseline Quic.HeapAlloc EthLib.Networking.Quic
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid)

def Spilled (p : Profile) (b : Buffers) (a : Address) :=
  inside (b.locals p) a 8 ∧ (a.toNat + 8 ≤ (b.work p).toNat ∨ (b.work p).toNat + 40 ≤ a.toNat)

def Keeps (p : Profile) (b : Buffers) (m t : Bytes) :=
  ∀ x, Spilled p b x → wordAt t x = wordAt m x

def deposit (p : Profile) (b : Buffers) (m : Bytes) (v : Varint) (dst : Address) :=
  written (written (written m (b.work p) (number v)) (b.cap p) 8) (b.cursor p) dst

structure Deposited (p : Profile) (b : Buffers) (m t : Bytes) (v : Varint) (dst : Address) : Prop where
  staged : Staged p b t v
  dest : wordAt t (b.cursor p) = dst
  stable : Stable p b t m
  packet : SamePacket b m t
  keeps : Keeps p b m t

variable {p : Profile} {b : Buffers} {m t u : Bytes} {v : Varint} {dst : Address}

theorem SamePacket.trans (a : SamePacket b m t) (d : SamePacket b t u) :
    SamePacket b m u := fun i hi => (d i hi).trans (a i hi)

theorem Keeps.trans (a : Keeps p b m t) (d : Keeps p b t u) :
    Keeps p b m u := fun x hx => (d x hx).trans (a x hx)


theorem Stable.compose (h : Stable p b t m) (k : Stable p b u t) : Stable p b u m :=
  fun a hx => (k a hx).trans (h a hx)

theorem Stable.write {x : Address} (hx : inside (b.scratch p) x 8) (m : Bytes) (w : Address) :
    Stable p b (written m x w) m := by
  intro a ha
  have outside : ¬ (x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + 8) :=
    fun hit => ha.2.2 (Quic.StreamFree.Registered.submem hx hit)
  simp only [written,Write.apply,if_neg outside]

theorem Served.stable (h : Served p b m t v) (g : Geometry p b) : Stable p b t m :=
  fun a ha => h.kept a (fun hit => ha.2.2 (Quic.StreamFree.Registered.submem g.outArea hit))

theorem Geometry.deposited (g : Geometry p b) (m : Bytes) (v : Varint) (dst : Address) :
    Deposited p b m (deposit p b m v dst) v dst := by
  have cap := g.capNat
  have cur := g.cursorNat
  unfold deposit
  refine ⟨⟨?_,?_⟩,wordWritten _ _ _,?_,?_,?_⟩
  · rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),wordWritten]
  · rw [wordPreserved _ _ _ _ (by omega),wordWritten]
  · exact (Stable.write g.valueCell.write _ _).compose
      ((Stable.write g.capCell.write _ _).compose (Stable.write g.cursorCell.write _ _))
  · exact (SamePacket.store g (.inr g.valueCell.write) _ _).trans
      ((SamePacket.store g (.inr g.capCell.write) _ _).trans
        (SamePacket.store g (.inr g.cursorCell.write) _ _))
  · intro x hx
    have := hx.2
    rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),
      wordPreserved _ _ _ _ (by omega)]

theorem Served.keeps (h : Served p b m t v) (g : Geometry p b) : Keeps p b m t := by
  intro x hx
  apply h.word (a := x) (subvalid g.frameValid hx.1)
  have := hx.2
  rw [g.outNat]
  omega

theorem Geometry.x86Return (g : Geometry p b) (sz : p.stack = 8) :
    Cell p b (b.childSP p) ∧ (b.childSP p).toNat + 8 = (b.fp p).toNat := by
  have below := g.below
  have := g.fp_nat
  have := g.child_nat
  have := g.stack_nat
  have := g.child_aligned
  have sub : inside (b.scratch p) (b.childSP p) 8 := by
    simp only [Buffers.scratch,writable,inside] at *
    omega
  unfold writable at below
  exact ⟨⟨Geometry.inStack sub,sub,subvalid g.scratch sub,by omega⟩,by omega⟩

theorem Deposited.link (h : Deposited p b m t v dst) (g : Geometry p b)
    (sz : p.stack = 8) (ret : Address) :
    Deposited p b m (written t (b.childSP p) ret) v dst := by
  obtain ⟨cell,addr⟩ := g.x86Return sz
  have := g.work_nat
  have := g.capNat
  have := g.cursorNat
  refine ⟨⟨?_,?_⟩,?_,h.stable.compose (Stable.write cell.write _ _),h.packet.trans (SamePacket.store g (.inr cell.write) t ret),?_⟩
  · rw [wordPreserved _ _ _ _ (by omega),h.staged.value]
  · rw [wordPreserved _ _ _ _ (by omega),h.staged.available]
  · rw [wordPreserved _ _ _ _ (by omega),h.dest]
  · intro x hx
    have lo : (b.fp p).toNat ≤ x.toNat := hx.1.1
    rw [wordPreserved _ _ _ _ (by omega),h.keeps _ hx]

theorem fin6 (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  have all : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  exact all k

end Quic.AckFrame.Registered
