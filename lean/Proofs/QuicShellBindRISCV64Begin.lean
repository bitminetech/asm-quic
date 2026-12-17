import Proofs.QuicShellBindRISCV64Steps
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

theorem contextByte (e : Loaded c l p s) (hi : i < 176) :
    (c.context p).Contains (plus (c.physical p.arg) i) := by
  have h := offset_in e.contextValid (inside_offset e.contextValid
    (d := 0) (w := 176) (show 0+176 ≤ 176 by decide) (by decide)) hi
  simpa [plus,Layout.context] using h

structure Begun (c : Layout) (p : Key) (s t : RAMMachine) (loc : Nat) : Prop
    extends At c p s t 13 loc where
  ctx : t.regs.get? .x9 = some p.arg
  input : t.regs.get? .x18 = some p.input
  output : t.regs.get? .x19 = some p.list
  status : t.regs.get? .x10 = some 1
  untouched : ∀ x, ¬ c.frame.Contains x → t.mem[x.toNat]? = s.mem[x.toNat]?

theorem begin_linux (e : Loaded c l p s)
    (input : Inputs .linux ((model c).reader s) p w)
    (full : Bool) (test : decide (4 ≤ w.sockets.length) = full) :
    ∃ t, Segment (engine c p env) p.ret s (beginPlan p .linuxRV) t ∧
      Begun c p s t (if full then 326 else 46) := by
  obtain ⟨u,head,h⟩ := prologue (env := env) e
  let n := BitVec.ofNat 64 w.sockets.length
  have value : word u (plus (c.physical p.arg) 8) = n := by
    have eq : word s (c.physical (plus p.arg 8)) = n := Option.some.inj input.count
    rw [e.contextMap _ (by decide)] at eq
    refine (wordCongr ?_).trans eq
    intro j hj
    apply h.outside
    apply e.contextFrame
    rw [show plus (plus (c.physical p.arg) 8) j = plus (c.physical p.arg) (8+j) by
      simp [plus,BitVec.ofNat_add,BitVec.add_assoc]]
    exact contextByte e (by omega)
  have check : zopz0zKzJ_u n 4 = full := by
    rw [← test]
    have size := input.valid.1
    simp [n,zopz0zKzJ_u,Sail.BitVec.toNatInt]
    omega
  let v30 := update p u 28 2 .x9 p.arg
  obtain ⟨r28,f30⟩ := step28 (env := env) e h.toAt _ ((h.regs .x10 (by decide)).trans e.arg)
  let v32 := update p v30 30 2 .x18 p.input
  obtain ⟨r30,f32⟩ := step30 (env := env) e f30 _ ((updateOther p u 28 2 .x9 .x11 p.arg (by decide) (by decide) (by decide)).trans ((h.regs .x11 (by decide)).trans e.input))
  let v34 := update p v32 32 2 .x19 p.list
  obtain ⟨r32,f34⟩ := step32 (env := env) e f32 _ ((updateOther p v30 30 2 .x18 .x12 p.input (by decide) (by decide) (by decide)).trans ((updateOther p u 28 2 .x9 .x12 p.arg (by decide) (by decide) (by decide)).trans ((h.regs .x12 (by decide)).trans e.list)))
  let v38 := update p v34 34 4 .x5 n
  obtain ⟨r34,f38⟩ := step34 (env := env) e f34 ((updateOther p v32 32 2 .x19 .x9 p.list (by decide) (by decide) (by decide)).trans ((updateOther p v30 30 2 .x18 .x9 p.input (by decide) (by decide) (by decide)).trans (updateHit p u 28 2 .x9 p.arg (by decide)))) n value
  let v40 := update p v38 38 2 .x10 1
  obtain ⟨r38,f40⟩ := step38 (env := env) e f38
  let v42 := update p v40 40 2 .x6 4
  obtain ⟨r40,f42⟩ := step40 (env := env) e f40
  have x5 := ((updateOther p v40 40 2 .x6 .x5 4 (by decide) (by decide) (by decide)).trans ((updateOther p v38 38 2 .x10 .x5 1 (by decide) (by decide) (by decide)).trans (updateHit p v34 34 4 .x5 n (by decide))))
  have x6 := (updateHit p v40 40 2 .x6 4 (by decide))
  have x9 := ((updateOther p v40 40 2 .x6 .x9 4 (by decide) (by decide) (by decide)).trans ((updateOther p v38 38 2 .x10 .x9 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 34 4 .x5 .x9 n (by decide) (by decide) (by decide)).trans ((updateOther p v32 32 2 .x19 .x9 p.list (by decide) (by decide) (by decide)).trans ((updateOther p v30 30 2 .x18 .x9 p.input (by decide) (by decide) (by decide)).trans (updateHit p u 28 2 .x9 p.arg (by decide)))))))
  have x18 := ((updateOther p v40 40 2 .x6 .x18 4 (by decide) (by decide) (by decide)).trans ((updateOther p v38 38 2 .x10 .x18 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 34 4 .x5 .x18 n (by decide) (by decide) (by decide)).trans ((updateOther p v32 32 2 .x19 .x18 p.list (by decide) (by decide) (by decide)).trans (updateHit p v30 30 2 .x18 p.input (by decide))))))
  have x19 := ((updateOther p v40 40 2 .x6 .x19 4 (by decide) (by decide) (by decide)).trans ((updateOther p v38 38 2 .x10 .x19 1 (by decide) (by decide) (by decide)).trans ((updateOther p v34 34 4 .x5 .x19 n (by decide) (by decide) (by decide)).trans (updateHit p v32 32 2 .x19 p.list (by decide)))))
  have x10 := ((updateOther p v40 40 2 .x6 .x10 4 (by decide) (by decide) (by decide)).trans (updateHit p v38 38 2 .x10 1 (by decide)))
  cases full with
  | false =>
    obtain ⟨edge,after⟩ := skip42 (env := env) e f42 n x5 4 x6 check
    refine ⟨_,((((((head.append r28).append r30).append r32).append r34).append r38).append r40).append edge,after,(branchOther p v42 42 4 46 false .x9 (by decide) (by decide)).trans x9,
      (branchOther p v42 42 4 46 false .x18 (by decide) (by decide)).trans x18,
      (branchOther p v42 42 4 46 false .x19 (by decide) (by decide)).trans x19,
      (branchOther p v42 42 4 46 false .x10 (by decide) (by decide)).trans x10,h.outside⟩
  | true =>
    obtain ⟨edge,after⟩ := take42 (env := env) e f42 n x5 4 x6 check
    refine ⟨_,((((((head.append r28).append r30).append r32).append r34).append r38).append r40).append edge,after,(branchOther p v42 42 4 326 true .x9 (by decide) (by decide)).trans x9,
      (branchOther p v42 42 4 326 true .x18 (by decide) (by decide)).trans x18,
      (branchOther p v42 42 4 326 true .x19 (by decide) (by decide)).trans x19,
      (branchOther p v42 42 4 326 true .x10 (by decide) (by decide)).trans x10,h.outside⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
