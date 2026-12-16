import Proofs.QuicDetectLossRISCV64Restore
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def returnTrace (p : Buffers) : List Event :=
  [event p 486 [(.read,slot p 0,8)],
   event p 488 [(.read,slot p 8,8)],
   event p 490 [(.read,slot p 16,8)],
   event p 492 [(.read,slot p 24,8)],
   event p 494 [(.read,slot p 32,8)],
   event p 496 [(.read,slot p 40,8)],
   event p 498 [(.read,slot p 48,8)],
   event p 500 [(.read,slot p 56,8)],
   event p 502 [(.read,slot p 64,8)],
   event p 504 [(.read,slot p 72,8)],
   event p 506 [(.read,slot p 80,8)],
   event p 508 [(.read,slot p 88,8)],
   event p 510 [(.read,slot p 96,8)],
   event p 512,event p 514]

theorem Restored.abi (h : Restored a s [2,27,26,25,24,23,22,21,20,19,18,9,8,1]) (f : CallFrame a s) :
    ∀ r, ¬ scratchReg r → a.initial.regs.get? r = s.regs.get? r := by
  intro r hr
  by_cases v : volatileReg r
  · simp only [volatileReg,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact h 1 (by decide)
    · exact h 2 (by decide)
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact h 8 (by decide)
    · exact h 9 (by decide)
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact h 18 (by decide)
    · exact h 19 (by decide)
    · exact h 20 (by decide)
    · exact h 21 (by decide)
    · exact h 22 (by decide)
    · exact h 23 (by decide)
    · exact h 24 (by decide)
    · exact h 25 (by decide)
    · exact h 26 (by decide)
    · exact h 27 (by decide)
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
    · exact False.elim (hr (by simp [scratchReg]))
  · exact f.1 r v

theorem return_run (e : Loaded l a) (h : Control a s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 486))
    (value : HasWord s 10 (status a.input.x)) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ bytes a t = bytes a s := by
  let p := buffers a
  let s0 := s
  have pc0 : At (a := a) l s0 486 := ⟨by rw [← buffer_entry e]; exact pc,h.fixed⟩
  have w0 : HasWord s0 2 (frame p) := h.sp
  have z0 : HasWord s0 10 (status a.input.x) := value
  have b0 : Restored a s0 [] := by intro _ h; contradiction
  have m0 : bytes a s0 = bytes a s := rfl
  obtain ⟨s1,r1,pc1,w1,z1,b1,m1⟩ := restore_one (dst := 1) (d := 0) e pc0 w0 z0 b0 m0
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x1)
    (mapReg _ .x1 (by rw [e.returning]; rfl)) h.saved.saved1
    (by decide) (by decide) 0 rfl rfl (by decide)
  obtain ⟨s2,r2,pc2,w2,z2,b2,m2⟩ := restore_one (dst := 8) (d := 8) e pc1 w1 z1 b1 m1
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x8)
    (mapReg _ .x8 (e.registers _ (by simp))) h.saved.saved8
    (by decide) (by decide) 8 rfl rfl (by decide)
  obtain ⟨s3,r3,pc3,w3,z3,b3,m3⟩ := restore_one (dst := 9) (d := 16) e pc2 w2 z2 b2 m2
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x9)
    (mapReg _ .x9 (e.registers _ (by simp))) h.saved.saved9
    (by decide) (by decide) 16 rfl rfl (by decide)
  obtain ⟨s4,r4,pc4,w4,z4,b4,m4⟩ := restore_one (dst := 18) (d := 24) e pc3 w3 z3 b3 m3
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x18)
    (mapReg _ .x18 (e.registers _ (by simp))) h.saved.saved18
    (by decide) (by decide) 24 rfl rfl (by decide)
  obtain ⟨s5,r5,pc5,w5,z5,b5,m5⟩ := restore_one (dst := 19) (d := 32) e pc4 w4 z4 b4 m4
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x19)
    (mapReg _ .x19 (e.registers _ (by simp))) h.saved.saved19
    (by decide) (by decide) 32 rfl rfl (by decide)
  obtain ⟨s6,r6,pc6,w6,z6,b6,m6⟩ := restore_one (dst := 20) (d := 40) e pc5 w5 z5 b5 m5
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x20)
    (mapReg _ .x20 (e.registers _ (by simp))) h.saved.saved20
    (by decide) (by decide) 40 rfl rfl (by decide)
  obtain ⟨s7,r7,pc7,w7,z7,b7,m7⟩ := restore_one (dst := 21) (d := 48) e pc6 w6 z6 b6 m6
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x21)
    (mapReg _ .x21 (e.registers _ (by simp))) h.saved.saved21
    (by decide) (by decide) 48 rfl rfl (by decide)
  obtain ⟨s8,r8,pc8,w8,z8,b8,m8⟩ := restore_one (dst := 22) (d := 56) e pc7 w7 z7 b7 m7
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x22)
    (mapReg _ .x22 (e.registers _ (by simp))) h.saved.saved22
    (by decide) (by decide) 56 rfl rfl (by decide)
  obtain ⟨s9,r9,pc9,w9,z9,b9,m9⟩ := restore_one (dst := 23) (d := 64) e pc8 w8 z8 b8 m8
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x23)
    (mapReg _ .x23 (e.registers _ (by simp))) h.saved.saved23
    (by decide) (by decide) 64 rfl rfl (by decide)
  obtain ⟨s10,r10,pc10,w10,z10,b10,m10⟩ := restore_one (dst := 24) (d := 72) e pc9 w9 z9 b9 m9
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x24)
    (mapReg _ .x24 (e.registers _ (by simp))) h.saved.saved24
    (by decide) (by decide) 72 rfl rfl (by decide)
  obtain ⟨s11,r11,pc11,w11,z11,b11,m11⟩ := restore_one (dst := 25) (d := 80) e pc10 w10 z10 b10 m10
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x25)
    (mapReg _ .x25 (e.registers _ (by simp))) h.saved.saved25
    (by decide) (by decide) 80 rfl rfl (by decide)
  obtain ⟨s12,r12,pc12,w12,z12,b12,m12⟩ := restore_one (dst := 26) (d := 88) e pc11 w11 z11 b11 m11
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x26)
    (mapReg _ .x26 (e.registers _ (by simp))) h.saved.saved26
    (by decide) (by decide) 88 rfl rfl (by decide)
  obtain ⟨s13,r13,pc13,w13,z13,b13,m13⟩ := restore_one (dst := 27) (d := 96) e pc12 w12 z12 b12 m12
    (by decide) (by decide) (by decide) (by decide) (reg a.initial .x27)
    (mapReg _ .x27 (e.registers _ (by simp))) h.saved.saved27
    (by decide) (by decide) 96 rfl rfl (by decide)
  have here : At (a := a) l s13 512 := pc13
  have back := one_addi (src := 2) (dst := 2) e here (by decide) (by decide) (by decide)
    _ w13 192 rfl
  have adj : frame p + sign_extend (m := 64) (192 : BitVec 12) = p.sp := by
    change p.sp - 192 + 192 = p.sp
    bv_omega
  rw [adj] at back
  let u := regStep l.actualEntry 512 s13 2 p.sp
  have atReturn : At (a := a) l u 514 := back.2
  have done : Restored a u [2,27,26,25,24,23,22,21,20,19,18,9,8,1] :=
    b13.extend (by decide) (mapReg _ .x2 (e.registers _ (by simp)))
  have present : HasWord u 10 (status a.input.x) := regStep_keeps z13 (by decide) (by decide) (by decide)
  have ra : u.regs.get? .x1 = some (continuation l) := (done 1 (by decide)).symm.trans e.returning
  obtain ⟨run,atEnd,fr⟩ := one_return e atReturn (by decide) ra rfl
  have path := r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (back.1.append run)))))))))))))
  have last : Restored a (jumpStep l.actualEntry 514 u (continuation l)) [2,27,26,25,24,23,22,21,20,19,18,9,8,1] := by
    intro i hi
    have np : xreg i ≠ .PC := by unfold xreg; split <;> decide
    have nn : xreg i ≠ .nextPC := by unfold xreg; split <;> decide
    rw [jumpStep,stage,read_put_other _ _ _ _ np,read_put_other _ _ _ _ nn,read_put_other _ _ _ _ nn]
    exact done i hi
  have frame : MemoryFrame (mutable .linuxRV p) (bytes a a.initial) (bytes a s13) := by
    rw [m13]; exact h.writes
  refine ⟨_,?_,⟨?_,jump_keeps present (by decide) (by decide),last.abi fr,fr.2,fr.retains,frame⟩,m13⟩
  · change Steps p.entry (returnTrace p) s _
    unfold returnTrace event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    unfold event at path
    rw [show p.entry = l.actualEntry from buffer_entry e] at path
    exact path
  · rw [buffer_return e]; exact atEnd

end Quic.DetectLoss.Machine.RISCV64
