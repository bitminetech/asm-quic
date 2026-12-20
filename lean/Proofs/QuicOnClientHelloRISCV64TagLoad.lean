import Proofs.QuicOnClientHelloTag
import Proofs.QuicOnClientHelloRISCV64DispatchSites
import Proofs.QuicOnClientHelloRISCV64Extension

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {tag : Nat}

def loadTagLog (b : Buffers) : List Event :=
  [⟨address b.entry 592,fetchWidth (address b.entry 592) 592,[(.read,cell .linuxRV b 144,8)]⟩]

theorem loadTagScope (e : Loaded l a) : Scoped .linuxRV a.b (loadTagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 592)
    (by change 592 + _ ≤ 1482;have := (fw 592).2;omega) (fw 592).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 144,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 144) 8 from
        .inr (.inr (.inl (g.frameRead (d := 144) (by decide) (by decide))))))) ?_
  exact .empty

structure Tagged (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur : Address)
    (payload xs : Wire) (q : Offers) (mark : Address) (tag : Nat) : Prop where
  data : PayloadAt l a s off cur payload xs q mark tag
  code : HasWord s 6 (BitVec.ofNat 64 tag)

theorem loadTag (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 592 cur payload xs q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((loadTagLog a.b).map Observation.step) s t ∧
      Tagged l a t 594 cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  obtain ⟨r,pos⟩ := one_load8 e f.pc (src := 2) (dst := 6) (by decide +kernel)
    (inst592 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ f.sp 144 rfl
    (cell .linuxRV a.b 144) rfl
    ⟨by decide,(wordSlot e.geometry (d := 144) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inl (e.geometry.frameRead (d := 144) (by decide) (by decide))))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have key : mappedBytes (mapping a s) (cell .linuxRV a.b 144) 8 = BitVec.ofNat 64 tag := by
    rw [mappedWord (e.geometry.frameFit (d := 144) (by decide))
      (show bytes a s = bytes a s from rfl)]
    exact h.key
  rw [key] at r pos
  let t := regStep l.actualEntry 592 s 6 (BitVec.ofNat 64 tag)
  change At (a := a) l t 594 at pos
  have path : Path engine .linuxRV a.b (loadTagLog a.b) s t := by
    have eq : reg s .x2 + 144 = cell .linuxRV a.b 144 := by rw [reg2 f.sp];rfl
    unfold loadTagLog
    rw [e.located.entry,← eq]
    exact r.path
  exact ⟨t,.block path (loadTagScope e),⟨⟨g.afterReg pos (by decide),h.loop.input,h.loop.cursor.regKeep (by decide)⟩,
    h.input,h.start.regKeep (by decide),h.last.regKeep (by decide),h.size.regKeep (by decide),h.key,h.bound⟩,
    word_set (validReg _ (by decide)) _⟩

end Quic.OnClientHello.RISCV64
