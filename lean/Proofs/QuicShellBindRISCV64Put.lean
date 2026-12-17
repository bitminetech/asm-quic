import Proofs.QuicShellBindRISCV64Decoded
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

open Quic.ShellSockaddr (Within)
variable {v : Word}

theorem tableByte (e : Loaded c l p s) (hn : n+8 ≤ 176) (hi : i < 8) :
    (c.context p).Contains (plus (plus (c.physical p.arg) n) i) :=
  offset_in e.contextValid (inside_offset e.contextValid (d := n) (w := 8) hn (by decide)) hi

theorem Saved.table (e : Loaded c l p s) (h : Saved c p s t 13)
    (hn : n+8 ≤ 176) (v : Word) :
    Saved c p s (patchWord t (plus (c.physical p.arg) n) v) 13 := by
  refine ⟨h.stable.write _ _ (fun j hj => (e.contextBacking _ (tableByte e hn hj)).2),?_,?_⟩
  · intro i hi j hj
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.saved i hi j hj
    intro b hb eq
    exact e.contextFrame _ ((BitVec.eq_of_toNat_eq eq).symm ▸ tableByte e hn hb)
      (stackByte e i hi j hj)
  · intro x away
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.frame x away
    intro j hj eq
    exact away (.inr (.inr ((BitVec.eq_of_toNat_eq eq).symm ▸ tableByte e hn hj)))

def putTable (c : Layout) (p : Key) (t : RAMMachine) (loc j : Nat) (value : Word) :=
  put (patchWord (stage p t loc 4) (plus (c.physical p.arg) j) value) .PC (plus p.entry (loc+4))

theorem putTableOther (c : Layout) (p : Key) (t : RAMMachine) (loc j : Nat) (v : Word)
    (q : Register) (x : q ≠ .PC) (y : q ≠ .nextPC) :
    (putTable c p t loc j v).regs.get? q = t.regs.get? q := by
  rw [putTable,read_put_other _ _ _ _ x,wordRegs]
  exact read_put_other _ _ _ _ y

theorem putTableTrace (e : Loaded c l p s) {loc : Nat} (f : At c p s t 13 loc)
    (site : loc ∈ offsets) (cpu : loc ∉ traps .bind) (hn : AlignedWord n)
    (imm : BitVec 12) (src base : regidx) (val ptr : Word)
    (dec : DecodedAt c p t loc 4 (.STORE (imm,src,base,8)))
    (address : ptr + sign_extend (m := 64) imm = plus p.arg n)
    (pointer : (rX_bits base).run (stage p t loc 4) = .ok ptr (stage p t loc 4))
    (value : (rX_bits src).run (stage p t loc 4) = .ok val (stage p t loc 4))
    (obs : observe .bind p t = some ⟨plus p.entry loc,4,[(.write,plus p.arg n,8)]⟩) :
    Segment (engine c p env) p.ret t [Quic.ShellUDP.Bind.cpu .bind .linuxRV p loc 4 (.buffer .write n 8)]
      (putTable c p t loc n val) ∧ At c p s (putTable c p t loc n val) 13 (loc+4) := by
  let u := stage p t loc 4
  let v := patchWord u (plus (c.physical p.arg) n) val
  have fu := f.toSaved.nextPC loc 4
  have fv : Saved c p s v 13 := Saved.table e fu hn.1 val
  have fit := hn.1
  have grant := e.contextWrite u fu.stable n hn
  have aligned : (plus p.arg n).toNat % 8 = 0 := by
    have eq := Quic.HeapAlloc.Registered.offset_nat e.geometry.buffer
      (d := n) (w := 8) fit (by decide)
    change (plus p.arg n).toNat = p.arg.toNat + n at eq
    rw [eq]
    have := e.geometry.aligned
    have := hn.2
    omega
  have effect : (executeSite (.STORE (imm,src,base,8))).run u = .ok (.Retire_Success ()) v :=
    run_store_word src imm grant aligned base pointer address value
  have npc : v.regs.get? .nextPC = some (plus p.entry (loc+4)) := by
    unfold v;rw [wordRegs];exact read_put _ _ _
  exact ⟨cpuStep e site f.pc cpu obs (retireAt e f.stable f.pc site dec effect npc) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,
    (putTableOther c p t loc n val .x2 (by decide) (by decide)).trans f.sp⟩

theorem tableEffect (e : Loaded c l p s) (data : Named c p w env t)
    (fit : n+8 ≤ 176) (loc : Nat) (v : Word) :
    let u := putTable c p t loc n v
    Named c p w env u ∧ Change p ((model c).reader t) ((model c).reader u) n 8 ∧
    ((model c).reader u).word p.list = ((model c).reader t).word p.list ∧
    ((model c).reader u).word (plus p.arg n) = some v := by
  intro u
  let m := patchWord (stage p t loc 4) (plus (c.physical p.arg) n) v
  have same (x : Word) (safe : ∀ j < 8, x ≠ plus (plus (c.physical p.arg) n) j) :
      u.mem[x.toNat]? = t.mem[x.toNat]? :=
    patchWord_outside (stage p t loc 4) (plus (c.physical p.arg) n) v x.toNat (fun j hj eq => safe j hj (BitVec.eq_of_toNat_eq eq))
  refine ⟨namedFrame e data ?_,tableChange e ?_,?_,?_⟩
  · intro x hx
    exact same x (fun _ hi eq => e.contextFrame _ (tableByte e fit hi) (eq ▸ hx))
  · intro j hj sep
    apply same
    intro i hi eq
    change plus (c.physical p.arg) j = plus (c.physical p.arg) n + BitVec.ofNat 64 i at eq
    rw [Bind.plus_add] at eq
    have := plusInj _ (by omega) (by omega) eq
    omega
  · apply congrArg some
    apply wordCongr
    intro i hi
    have report : (c.report p).Contains (plus (c.physical p.list) i) :=
      offset_in e.native.eventsValid (show inside (c.report p) (c.physical p.list) 40 from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) (show i < 40 by omega)
    exact same _ (fun _ hk eq => e.contextReport _ (tableByte e fit hk) (eq ▸ report))
  · rw [tableWord e _ _ (by omega)]
    exact congrArg some (wordWrite (stage p t loc 4) _ v)

theorem indexEffect (e : Loaded c l p s) (data : Named c p w env t)
    (loc : Nat) (v : Word) :
    let u := emit c p t loc 0 v
    Named c p w env u ∧ Change p ((model c).reader t) ((model c).reader u) 0 0 ∧
    ((model c).reader u).word p.list = some v := by
  intro u
  have same (x : Word) (safe : ¬ (c.report p).Contains x) :
      u.mem[x.toNat]? = t.mem[x.toNat]? := by
    change (patchWord (stage p t loc 4) (plus (c.physical p.list) 0) v).mem[x.toNat]? = _
    rw [patchWord_outside _ _ _ _ ?_]
    · rfl
    intro i hi eq
    exact safe ((BitVec.eq_of_toNat_eq eq).symm ▸ slotByte e (n := 0) (by decide) hi)
  refine ⟨namedFrame e data ?_,tableChange e ?_,?_⟩
  · exact fun x hx => same x (fun hit => e.native.apart x hit hx)
  · exact fun _ hj _ => same _ (e.contextReport _ (contextByte e hj))
  · simpa [plus] using (emitField e t (n := 0) (by decide) loc v).hit

end Quic.ShellUDP.Bind.RISCV64.BindProof
