import Proofs.QuicRefAckedRISCV64Route
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



def openTrace (p : Buffers) (ref : Address) (k : UInt8) :=
  firstTrace p ++ locateTrace p ++ [tagEvent p ref] ++ routeTrace p k

theorem dispatch (e : Loaded l a) (present : Scratch a.initial) :
    ∃ t, Steps (buffers a).entry (openTrace (buffers a) (frameRef a) (tag a)) a.initial t ∧
      Gate a t ∧ t.regs.get? .PC = some (address (buffers a).entry (if tag a = 2 ∨ tag a = 7 then 44 else 106)) := by
  obtain ⟨s,r0,f⟩ := boot e present
  obtain ⟨u,r1,g⟩ := locate_run e f
  obtain ⟨v,r2,j⟩ := read_tag e g
  obtain ⟨t,r3,h,pc⟩ := route_run e j
  exact ⟨t,((r0.append r1).append r2).append r3,h,pc⟩

theorem ignore_run (e : Loaded l a) (present : Scratch a.initial)
    (skip : ¬ (tag a = 2 ∨ tag a = 7)) :
    let p := buffers a
    ∃ t, Steps p.entry (openTrace p (frameRef a) (tag a) ++ returnTrace p) a.initial t ∧
      Returned a t ∧ View p (arena a t) (arena a a.initial) ∧
      Result p.extent (input a).toNat (arena a a.initial) a.input.offsets [] (arena a a.initial) := by
  obtain ⟨s,path,h,pc⟩ := dispatch e present
  rw [if_neg skip] at pc
  obtain ⟨t,tail,abi,mem⟩ := return_run e h.toControl pc h.scratch.temps
  refine ⟨t,path.append tail,abi,?_,?_⟩
  · unfold arena
    rw [mem]
    exact h.stack.state e.geometry
  · unfold tag at skip
    simp only [Result,action,if_neg skip]
    exact ⟨trivial,trivial⟩

end Quic.RefAcked.RISCV64
