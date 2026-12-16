import Proofs.QuicStreamAdvanceRISCV64Prologue
import Proofs.QuicHeapFreeRISCV64Fetch
import Proofs.QuicRefLostRISCV64Control
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

theorem Scratch.temps (h : Scratch s) : StreamAdvance.RISCV64.Scratch s := by
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h _ (by decide)

def scratchReg (r : Register) : Prop :=
  r ∈ [.PC,.nextPC,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]

structure Returned (a : Invocation) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some (buffers a).ret
  zero : s.regs.get? .x10 = some 0
  temps : StreamAdvance.RISCV64.Scratch s
  regs : ∀ r, ¬ scratchReg r → a.initial.regs.get? r = s.regs.get? r
  footprint : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s
  writes : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) (bytes a s)


def Restored (a : Invocation) (s : RAMMachine) (rs : List Nat) : Prop :=
  ∀ i ∈ rs, a.initial.regs.get? (xreg i) = s.regs.get? (xreg i)

theorem Restored.extend {rs : List Nat} {base : Address} {off dst : Nat} {v : Address}
    (h : Restored a s rs) (known : WritesReg dst) (init : HasWord a.initial dst v) :
    Restored a (regStep base off s dst v) (dst :: rs) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | member
  · have nz : i ≠ 0 := by rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (word_seen init nz).trans (word_seen (word_set known v) nz).symm
  by_cases same : xreg i = xreg dst
  · rw [same]
    have nz : dst ≠ 0 := by rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (word_seen init nz).trans (word_seen (word_set known v) nz).symm
  have pc : xreg i ≠ .PC := by unfold xreg; split <;> decide
  have npc : xreg i ≠ .nextPC := by unfold xreg; split <;> decide
  rw [regStep,stage,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ same,read_put_other _ _ _ _ npc]
  exact h i member

theorem restore_one (e : Loaded l a) {off dst d : Nat} {rs : List Nat} {m : Bytes}
    (h : At (a := a) l s off) (sp : HasWord s 2 (frame (buffers a))) (zero : HasWord s 10 0)
    (rest : Restored a s rs) (mem : bytes a s = m)
    (site : off ∈ rvSites) (known : WritesReg dst) (notSp : xreg 2 ≠ xreg dst) (notRet : xreg 10 ≠ xreg dst)
    (v : Address) (init : HasWord a.initial dst v)
    (value : wordAt m (slot (buffers a) d) = v)
    (fit : d+8 ≤ 112) (align : d%8 = 0)
    (imm : BitVec 12) (enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .LOAD (imm,r 2,r (BitVec.ofNat 5 dst),false,8))
    (eq : sign_extend (m := 64) imm = BitVec.ofNat 64 d)
    (offsets : off = 248 ∧ d = 0 ∨
        off = 250 ∧ d = 8 ∨
        off = 252 ∧ d = 16 ∨
        off = 254 ∧ d = 24 ∨
        off = 256 ∧ d = 32 ∨
        off = 258 ∧ d = 40 ∨
        off = 260 ∧ d = 48 ∨
        off = 262 ∧ d = 56 ∨
        off = 264 ∧ d = 64 ∨
        off = 266 ∧ d = 72) :
    let p := buffers a
    ∃ t, Steps l.actualEntry [event p off [(.read,slot p d,8)]] s t ∧
      At (a := a) l t (off + instructionWidth off) ∧ HasWord t 2 (frame p) ∧
      HasWord t 10 0 ∧ Restored a t (dst :: rs) ∧ bytes a t = m ∧ HeapFree.RISCV64.PresentAfter s t := by
  let p := buffers a
  have scope := (stackScope e d fit align).1
  have step := one_load8 (src := 2) e h site (by decide) known (frame p)
    sp imm enc (slot p d) (by rw [eq]; rfl) scope
  have data := (mappedWord (stackFit e.geometry fit).2.2 mem).trans value
  have obs : observe (address l.actualEntry off) off s = event p off [(.read,slot p d,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    have rsp : reg s .x2 = frame p := by
      have atSP : s.regs.get? .x2 = some (frame p) := sp
      rw [reg,atSP]; rfl
    rcases offsets with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [observe,rsp,slot]
  dsimp only at step
  rw [data,obs] at step
  exact ⟨_,step.1,step.2,regStep_keeps sp notSp (by decide) (by decide),
    regStep_keeps zero notRet (by decide) (by decide),rest.extend known init,mem,
    ((HeapFree.RISCV64.present_put _ _ _).trans (HeapFree.RISCV64.present_put _ _ _)).trans (HeapFree.RISCV64.present_put _ _ _)⟩

end Quic.RefLost.RISCV64
