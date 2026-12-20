import Proofs.QuicTPReadRISCV64Output

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



def limitPairLog (b : Buffers) (j : Nat) : List Event :=
  let off := 932+6*j
  [⟨address b.entry off,fetchWidth (address b.entry off) off,[(.read,cell .linuxRV b (176+8*j),8)]⟩,
   ⟨address b.entry (off+2),fetchWidth (address b.entry (off+2)) (off+2),[(.write,fieldAddr b (2040+8*j),8)]⟩]

variable {j : Nat}

theorem limitPairScope (e : Loaded l a) (hi : j < 9) : Scoped .linuxRV a.b (limitPairLog a.b j) := by
  have g := e.geometry
  have fw (k : Nat) : 0 < fetchWidth (address a.b.entry k) k ∧ fetchWidth (address a.b.entry k) k ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 932+6*j)
    (by change 932+6*j+_ ≤ 1088;have := (fw (932+6*j)).2;omega) (fw _).1
    (singleAccess (x := (.read,cell .linuxRV a.b (176+8*j),8))
      (show reads .linuxRV a.b _ _ from .inr (.inr (g.frameRead (by change 176+8*j+8 ≤ 272;omega) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 932+6*j+2)
    (by change 932+6*j+2+_ ≤ 1088;have := (fw (932+6*j+2)).2;omega) (fw _).1
    (singleAccess (x := (.write,fieldAddr a.b (2040+8*j),8))
      (show writes .linuxRV a.b _ _ from .inl (g.connectionRead (by unfold extent;omega))))) .empty

theorem limitLoad (e : Loaded l a) (hi : j < 9) (h : PublishAt l a s (932+6*j) m q j) :
    ∃ u, Path engine .linuxRV a.b ((limitPairLog a.b j).take 1) s u ∧
      PublishAt l a u (932+6*j+2) m q j ∧ HasWord u 6 (BitVec.ofNat 64 (limitAt q.limits j)) := by
  have g := e.geometry
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  obtain ⟨site,_,width,_,dec,_⟩ := publishOps hi s
  have fit : 176+8*j+8 ≤ frame .linuxRV := by change 176+8*j+8 ≤ 272;omega
  let ptr := cell .linuxRV a.b (176+8*j)
  have ok : canRead a.b ptr 8 := ⟨by decide,g.cellAligned fit (by omega),.inr (.inr (g.frameRead fit (by decide)))⟩
  obtain ⟨run,pc⟩ := one_load8 e h.pc (src := 2) (dst := 6) site
    (dec (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp
    (BitVec.ofNat 12 (176+8*j)) (by rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    ptr (by rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val : mappedBytes (mapping a s) ptr 8 = BitVec.ofNat 64 (limitAt q.limits j) :=
    (mappedWord (g.frameFit fit) rfl).trans (h.mem.load g hi)
  rw [val] at run pc
  rw [width] at pc
  let u := regStep l.actualEntry (932+6*j) s 6 (BitVec.ofNat 64 (limitAt q.limits j))
  have log : [observe (address l.actualEntry (932+6*j)) (932+6*j) s] = (limitPairLog a.b j).take 1 := by
    rw [← e.located.entry]
    have sp := reg2 h.sp
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [observe,limitPairLog,cell,sp]
  refine ⟨u,?_,⟨pc,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.seen.regKeep (by decide),
    h.base.regKeep (by decide),h.outside,h.mem⟩,word_set (validReg _ (by decide)) _⟩
  rw [← log];exact run.path

end Quic.TPRead.RISCV64
