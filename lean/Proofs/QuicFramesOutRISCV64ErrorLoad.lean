import Proofs.QuicFramesOutNormal
import Proofs.QuicFramesOutRISCV64Staging
import Proofs.QuicFramesOutRISCV64Tag

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite Placed)

def tagLog (b : Buffers) :=
  if b.flags &&& 1024 = 0 then transportTagLog b 0 else applicationTagLog b 0

theorem writeTag (e : Loaded l a) (h : Opened l a s (choicePc a.b))
    (normal : regular a.b) (fit : a.b.start + 0 < 1184) :
    ∃ t m, Path engine .linuxRV a.b (tagLog a.b) s t ∧ Scoped .linuxRV a.b (tagLog a.b) ∧
      Active l a t 280 0 ∧ Installed .linuxRV a.b m (bytes a t) (dataSlots a) ∧
      Placed (bytes a a.initial) m (a.b.atByte 0) [closeTag a.b] := by
  rw [choicePc] at h
  rw [tagLog,closeTag]
  by_cases eq : a.b.flags &&& 1024 = 0
  · rw [if_pos eq] at h
    rw [if_pos eq,if_pos eq]
    obtain ⟨t,path,go,wrote⟩ := transportTag e h.1 fit
    obtain ⟨m,wire,bank⟩ := h.2.placed e.geometry fit wrote.single
    exact ⟨t,m,path,transportTagScope e fit,go,bank,wire⟩
  · rw [if_neg eq,if_neg (show ¬ a.b.space ≠ 2 from fun ne => ne (normal.resolve_left eq))] at h
    rw [if_neg eq,if_neg eq]
    obtain ⟨t,path,go,wrote⟩ := applicationTag e h.1 fit
    obtain ⟨m,wire,bank⟩ := h.2.placed e.geometry fit wrote.single
    exact ⟨t,m,path,applicationTagScope e fit,go,bank,wire⟩

def errorLoadLog (b : Buffers) : List Event :=
  [⟨address b.entry 280,fetchWidth (address b.entry 280) 280,[]⟩,
   ⟨address b.entry 284,fetchWidth (address b.entry 284) 284,[(.read,b.connection+80,8)]⟩]

theorem errorLoadScope (e : Loaded l a) : Scoped .linuxRV a.b (errorLoadLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 280)
    (by change 280 + _ ≤ 1012;have := (fw 280).2;omega) (fw 280).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 284)
    (by change 284 + _ ≤ 1012;have := (fw 284).2;omega) (fw 284).1 (singleAccess
      (x := (.read,a.b.connection+80,8)) (.inl (g.connectionRead (i := 80) (by decide))))) ?_
  exact .empty

theorem errorLoad (e : Loaded l a) (h : Active l a s 280 0)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (fit : a.b.start+0 < 1184) (wire : Placed (bytes a a.initial) m (a.b.atByte 0) [closeTag a.b]) :
    ∃ t, Path engine .linuxRV a.b (errorLoadLog a.b) s t ∧
      Active l a t 286 0 ∧ Installed .linuxRV a.b m (bytes a t) (dataSlots a) ∧
      HasWord t 10 (a.b.atByte 1) ∧ HasWord t 11 a.b.error.toBitVec := by
  have g := e.geometry
  have hit := g.connectionRead (i := 80) (by decide)
  have valid : (a.b.connection+80).toNat+8 ≤ 2^64 := subvalid g.state hit
  have err := bank.afterTag g e.fields (fun v fit => mappedWord fit rfl) fit wire
  have p0 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 19) (dst := 10) (by decide +kernel)
    (inst280 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.cursor 1 rfl
  let u := regStep l.actualEntry 280 s 10 (a.b.atByte 0+1)
  change At (a := a) l u 284 at p1
  have h1 : Active l a u 284 0 := h.regNext p1 (by decide)
  have dest : HasWord u 10 (a.b.atByte 1) := by
    rw [← atByte_next a.b 0]
    exact word_set (validReg _ (by decide)) _
  have rd : canRead a.b (a.b.connection+80) 8 :=
    ⟨by decide,g.connAligned (i := 80) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u) (a.b.connection+80) 8 = a.b.error.toBitVec :=
    (mappedWord valid rfl).trans err
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 9) (dst := 11) (by decide +kernel)
    (inst284 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h1.connection 80 rfl (a.b.connection+80) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv1 p2
  let t := regStep l.actualEntry 284 u 11 a.b.error.toBitVec
  change At (a := a) l t 286 at p2
  have src : reg u .x9 = a.b.connection := by
    have q : u.regs.get? .x9 = some a.b.connection := h1.connection
    simp [reg,q]
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 284,
    fetchWidth (address l.actualEntry 284) 284,[(.read,reg u .x9+80,8)]⟩] u t at r1
  rw [src] at r1
  refine ⟨t,?_,h1.regNext p2 (by decide),bank,dest.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
  rw [errorLoadLog,e.located.entry]
  exact mv0.path.append r1

end Quic.FramesOut.RISCV64
