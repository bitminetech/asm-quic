import Proofs.QuicShellReceiveRISCV64Reply
import Proofs.QuicShellReceiveHeader

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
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

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellReceive (Input Datagram)
open Quic.ShellSockaddr.RISCV64 (read)
variable {w : Input} {past : Prefix} {off i : Nat} {fd : Word}
set_option linter.unusedSimpArgs false


def emit (c : Layout) (p : Key) (t : RAMMachine) (loc j : Nat) (value : Word) :=
  put (patchWord (stage p t loc 4) (plus (c.physical p.list) j) value) .PC (plus p.entry (loc+4))

theorem emitOther (c : Layout) (p : Key) (t : RAMMachine) (loc j : Nat) (v : Word)
    (q : Register) (x : q ≠ .PC) (y : q ≠ .nextPC) :
    (emit c p t loc j v).regs.get? q = t.regs.get? q := by
  rw [emit,read_put_other _ _ _ _ x,wordRegs]
  exact read_put_other _ _ _ _ y

theorem eventAt (e : Loaded c l p s) (hi : i < p.extent) :
    (c.events p).Contains (plus (c.physical p.list) i) := by
  rw [← e.native.linear _ hi]
  exact eventByte e hi

theorem emitStack (e : Loaded c l p s) (t : RAMMachine) (loc j : Nat) (val : Word)
    (fit : j+8 ≤ p.extent) (v : Address) (hit : c.frame.Contains v) :
    read (emit c p t loc j val) v = read t v := by
  let u := stage p t loc 4
  change read (patchWord u (plus (c.physical p.list) j) val) v = read u v
  unfold Quic.ShellSockaddr.RISCV64.read
  rw [patchWord_outside _ _ _ _ ?_]
  intro b hb eq
  have same := BitVec.eq_of_toNat_eq eq
  rw [plus_add] at same
  exact e.native.apart v (same.symm ▸ eventAt e (i := j+b) (by omega)) hit

theorem emitPut (e : Loaded c l p s) (t : RAMMachine) (loc j : Nat) (val : Word)
    (fit : j+8 ≤ p.extent) :
    Put p j val ((model c).reader t) ((model c).reader (emit c p t loc j val)) := by
  let u := stage p t loc 4
  let v := patchWord u (plus (c.physical p.list) j) val
  have same (k : Nat) (hk : k < p.extent) (away : k < j ∨ j+8 ≤ k) :
      read v (c.physical (plus p.list k)) = read t (c.physical (plus p.list k)) := by
    unfold Quic.ShellSockaddr.RISCV64.read v
    rw [e.native.linear _ hk,patchWord_outside _ _ _ _ ?_]
    · rfl
    intro b hb eq
    have bad := BitVec.eq_of_toNat_eq eq
    rw [plus_add] at bad
    have lim := e.geometry.endPtr
    have := plusInj _ (by omega) (by omega) bad
    omega
  refine ⟨⟨?_,same⟩,?_⟩
  · intro k _ hi sep
    exact congrArg some (wordPreserved e hi (fun b _ _ => same b (by omega) (by omega)))
  · change some (word v (c.physical (plus p.list j))) = _
    rw [e.native.linear _ (by omega),wordWrite]

theorem emitTrace (e : Loaded c l p s) {loc j : Nat} (f : At c p s t 13 loc)
    (site : loc ∈ offsets) (cpu : loc ∉ traps .receive) (fit : j+8 ≤ p.extent) (al : j%8 = 0)
    (imm : BitVec 12) (src base : regidx) (val ptr : Word)
    (dec : DecodedAt c p t loc 4 (.STORE (imm,src,base,8)))
    (address : ptr + sign_extend (m := 64) imm = plus p.list j)
    (pointer : (rX_bits base).run (stage p t loc 4) = .ok ptr (stage p t loc 4))
    (value : (rX_bits src).run (stage p t loc 4) = .ok val (stage p t loc 4))
    (obs : observe .receive p t = some ⟨plus p.entry loc,4,[(.write,plus p.list j,8)]⟩) :
    Segment (engine c p env) p.ret t [Receive.cpu .receive .linuxRV p loc 4 (.store j 8)]
      (emit c p t loc j val) ∧ At c p s (emit c p t loc j val) 13 (loc+4) := by
  let u := stage p t loc 4
  let v := patchWord u (plus (c.physical p.list) j) val
  have fu := f.toSaved.nextPC loc 4
  have fr : Frame c p 0 u v := by
    intro i away
    apply patchWord_outside
    intro b hb eq
    apply away _ (.inr ⟨j+b,Nat.zero_le _,by omega,rfl⟩)
    rw [← plus_add];exact eq
  have fv : Saved c p s v 13 :=
    Saved.tail e fu fr (by unfold v;rw [wordRegs];exact fu.stable.controls)
      (RetainsRAM.patchList u _ (List.range 8) (fun i => (val >>> (8 * i)).setWidth 8))
  have grant := e.partWrite u fu.stable j fit al
  have aligned : (plus p.list j).toNat % 8 = 0 := by
    rw [cursorNat e.geometry (by omega)]
    have := e.geometry.listAlign
    omega
  have effect : (executeSite (.STORE (imm,src,base,8))).run u = .ok (.Retire_Success ()) v :=
    run_store_word src imm grant aligned base pointer address value
  have npc : v.regs.get? .nextPC = some (plus p.entry (loc+4)) := by
    unfold v;rw [wordRegs];exact read_put _ _ _
  exact ⟨cpuStep e site f.pc cpu obs (retireAt e f.stable f.pc site dec effect npc) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,
    (emitOther c p t loc j val .x2 (by decide) (by decide)).trans f.sp⟩

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
