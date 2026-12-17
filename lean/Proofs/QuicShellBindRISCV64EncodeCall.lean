import Proofs.QuicShellBindRISCV64EncodeEntry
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

open Quic.ShellBind (Report)
variable {r : Report}

theorem callEffect (s : RAMMachine) (pc next : Address) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (Quic.ShellInit.RISCV64.r 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + sign_extend (m := 64) offset)) .x1 next) := by
  have link (m : RAMMachine) : (wX_bits (Quic.ShellInit.RISCV64.r 1) next).run m = .ok () (put m .x1 next) := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    permit_jump s _ aligned compressed, link]


def encodeCallee (p : Key) (t : RAMMachine) :=
  let base := ShellSockaddr.Registered.linkedEntry .linuxRV+p.slide
  put (put (put (stage p t 194 4) .nextPC base) .x1 (plus p.entry 198)) .PC base

theorem encodeCalleeOther (p : Key) (t : RAMMachine) (r : Register)
    (ok : r ∉ [Register.PC,.nextPC,.x1]) :
    (encodeCallee p t).regs.get? r = t.regs.get? r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  simp only [encodeCallee,stage,read_put_other _ _ _ _ ok.1,
    read_put_other _ _ _ _ ok.2.1,read_put_other _ _ _ _ ok.2.2]

theorem step194 (e : Loaded c l p s) (f : At c p s t 13 194) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 194 4 .none] (encodeCallee p t) ∧
    Saved c p s (encodeCallee p t) 13 := by
  let u := stage p t 194 4
  let base := ShellSockaddr.Registered.linkedEntry .linuxRV+p.slide
  have fu := f.toSaved.nextPC 194 4
  have atPC : u.regs.get? .PC = some (plus p.entry 194) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have atNext : u.regs.get? .nextPC = some (plus p.entry 198) := read_put _ _ _
  have target : plus p.entry 194 + sign_extend (m := 64) ((-450) : BitVec 21) = base := by
    have entry : p.entry = (image .bind .linuxRV).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change p.entry + BitVec.ofNat 64 194 + (-450 : Address) = _
    rw [entry,BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm p.slide]
    rfl
  have aligned := (e.encodeFetch _ fu.stable 0 (by decide)).1
  have effect := callEffect u _ _ (-450) atPC atNext
    (by rw [target]; simpa [plus,base] using aligned) (zca e fu.stable)
  rw [target] at effect
  have dec := decoded194 e f
  have obs : observe .bind p t = some ⟨plus p.entry 194,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 194 (by decide)]
    rfl
  have dest := (read_put_other (put u .nextPC base) .x1 .nextPC (plus p.entry 198) (by decide)).trans
    (read_put u .nextPC base)
  have retired := retireAt e f.stable f.pc (by decide) dec effect dest
  exact ⟨cpuStep e (by decide) f.pc (by decide) obs retired (.nil _),
    ((fu.putReg .nextPC base (by decide)).putReg .x1 (plus p.entry 198) (by decide)).putReg
      .PC base (by decide)⟩

theorem call_encode_linux (e : Loaded c l p s) (w : Input)
    (h : Positioned c p s u 188 r (some fd)) :
    ∃ t, Segment (engine c p env) p.ret u [cpu .bind .linuxRV p 188 2 .none,cpu .bind .linuxRV p 190 2 .none,cpu .bind .linuxRV p 192 2 .none,cpu .bind .linuxRV p 194 4 .none] t ∧
      EncodedEntry c p s w r fd t := by
  let v70 := update p u 188 2 .x10 p.input
  obtain ⟨run70,f70⟩ := step188 (env := env) e h.toAt p.input h.input
  let v71 := update p v70 190 2 .x11 (p.frame .bind .linuxRV+112)
  obtain ⟨run71,f71⟩ := step190 (env := env) e f70 _ ((updateOther p u 188 2 .x10 .x2 p.input (by decide) (by decide) (by decide)).trans h.sp)
  let v72 := update p v71 192 2 .x12 (p.frame .bind .linuxRV+144)
  obtain ⟨run72,f72⟩ := step192 (env := env) e f71 _ ((updateOther p v70 190 2 .x11 .x2 (p.frame .bind .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p u 188 2 .x10 .x2 p.input (by decide) (by decide) (by decide)).trans h.sp))
  obtain ⟨call,saved⟩ := step194 (env := env) e f72
  refine ⟨_,((run70.append run71).append run72).append call,saved,⟨?_,?_,?_,?_,h.draft⟩,read_put _ _ _,?_,?_,?_,?_,?_⟩
  · exact (encodeCalleeOther p v72 .x9 (by decide)).trans ((updateOther p v71 192 2 .x12 .x9 (p.frame .bind .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v70 190 2 .x11 .x9 (p.frame .bind .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p u 188 2 .x10 .x9 p.input (by decide) (by decide) (by decide)).trans h.ctx)))
  · exact (encodeCalleeOther p v72 .x18 (by decide)).trans ((updateOther p v71 192 2 .x12 .x18 (p.frame .bind .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v70 190 2 .x11 .x18 (p.frame .bind .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p u 188 2 .x10 .x18 p.input (by decide) (by decide) (by decide)).trans h.input)))
  · exact (encodeCalleeOther p v72 .x19 (by decide)).trans ((updateOther p v71 192 2 .x12 .x19 (p.frame .bind .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v70 190 2 .x11 .x19 (p.frame .bind .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p u 188 2 .x10 .x19 p.input (by decide) (by decide) (by decide)).trans h.output)))
  · intro y eq;cases eq;exact (encodeCalleeOther p v72 .x20 (by decide)).trans ((updateOther p v71 192 2 .x12 .x20 (p.frame .bind .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v70 190 2 .x11 .x20 (p.frame .bind .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p u 188 2 .x10 .x20 p.input (by decide) (by decide) (by decide)).trans (h.handle fd rfl))))
  · exact (encodeCalleeOther p v72 .x2 (by decide)).trans ((updateOther p v71 192 2 .x12 .x2 (p.frame .bind .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v70 190 2 .x11 .x2 (p.frame .bind .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p u 188 2 .x10 .x2 p.input (by decide) (by decide) (by decide)).trans h.sp)))
  · exact (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _)
  · exact (encodeCalleeOther p v72 .x10 (by decide)).trans ((updateOther p v71 192 2 .x12 .x10 (p.frame .bind .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v70 190 2 .x11 .x10 (p.frame .bind .linuxRV+112) (by decide) (by decide) (by decide)).trans (updateHit p u 188 2 .x10 p.input (by decide))))
  · exact (encodeCalleeOther p v72 .x11 (by decide)).trans ((updateOther p v71 192 2 .x12 .x11 (p.frame .bind .linuxRV+144) (by decide) (by decide) (by decide)).trans (updateHit p v70 190 2 .x11 (p.frame .bind .linuxRV+112) (by decide)))
  · exact (encodeCalleeOther p v72 .x12 (by decide)).trans (updateHit p v71 192 2 .x12 (p.frame .bind .linuxRV+144) (by decide))

end Quic.ShellUDP.Bind.RISCV64.BindProof
