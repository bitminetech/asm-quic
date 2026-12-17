import Proofs.QuicShellSendRISCV64Entry
import Proofs.QuicShellSendCursor

noncomputable section
namespace Quic.ShellUDP.RISCV64.SendProof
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

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}
set_option linter.unusedSimpArgs false

variable {off next : Nat} {d : Packet} {fd : Word}

theorem indexAddr (arg id : Word) (small : id.toNat < 4) :
    id*40+arg+16#64 = plus arg (16+40 * id.toNat) := by
  have values : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by
    simp only [← BitVec.toNat_inj]
    simp
    omega
  rw [BitVec.add_comm _ arg]
  rcases values with rfl|rfl|rfl|rfl <;> rw [BitVec.add_assoc] <;> rfl

theorem step90 (e : Loaded c l p s) (f : At c p s t 13 90)
    (id : Word) (small : id.toNat < 4)
    (src : t.regs.get? .x21 = some (id*40+p.arg)) (value : Word)
    (word : mappedBytes c.mapping (plus p.arg (16+40 * id.toNat)) 8 = value) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 90 4 (.buffer .read (16+40 * id.toNat) 8)]
      (update p t 90 4 .x22 value) ∧
    At c p s (update p t 90 4 .x22 value) 13 94 := by
  refine regStep e f (by decide) (by decide) (decoded90 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 90 4
    have fu := f.toSaved.nextPC 90 4
    have src' := read21 u _ ((read_put_other _ .nextPC .x21 _ (by decide)).trans src)
    change (execute_LOAD 16 (r 21) (r 22) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write22 u value)
    change (vmem_read (r 21) (16#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · rw [indexAddr _ _ small,← word]
      exact e.contextRead _ fu.stable _ ⟨by omega,by omega⟩
    · rw [indexAddr _ _ small]
      exact alignedOffset _ _ e.geometry.aligned (by omega)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 90 (by decide)]
    change (do let x ← t.regs.get? .x21
               pure (⟨plus p.entry 90,4,[(.read,x+16,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data]
    exact indexAddr _ _ small

theorem step94 (e : Loaded c l p s) (f : At c p s t 13 94)
    (x : Word) (hx : t.regs.get? .x20 = some x) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 94 4 .none]
      (update p t 94 4 .x10 (x+24)) ∧
    At c p s (update p t 94 4 .x10 (x+24)) 13 98 := by
  refine regStep e f (by decide) (by decide) (decoded94 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 94 4
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    exact add_immediate 24 (r 20) (r 10) x rx (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 94 (by decide)]
    rfl

theorem step98 (e : Loaded c l p s) (f : At c p s t 13 98)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 98 2 .none]
      (update p t 98 2 .x11 (x+112)) ∧
    At c p s (update p t 98 2 .x11 (x+112)) 13 100 := by
  refine regStep e f (by decide) (by decide) (decoded98 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 98 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 98 (by decide)]
    rfl

theorem step100 (e : Loaded c l p s) (f : At c p s t 13 100)
    (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 100 2 .none]
      (update p t 100 2 .x12 (x+144)) ∧
    At c p s (update p t 100 2 .x12 (x+144)) 13 102 := by
  refine regStep e f (by decide) (by decide) (decoded100 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 100 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 144 (r 2) (r 12) x rx (write12 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 100 (by decide)]
    rfl

theorem callEffect (s : RAMMachine) (pc next : Address) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (r 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + sign_extend (m := 64) offset)) .x1 next) := by
  have link (m : RAMMachine) : (wX_bits (r 1) next).run m = .ok () (put m .x1 next) := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    permit_jump s _ aligned compressed, link]


def callee (p : Key) (t : RAMMachine) :=
  let base := (image .send .linuxRV).adapter+p.slide
  put (put (put (stage p t 102 4) .nextPC base) .x1 (plus p.entry 106)) .PC base

theorem calleeOther (p : Key) (t : RAMMachine) (r : Register)
    (ok : r ∉ [Register.PC,.nextPC,.x1]) :
    (callee p t).regs.get? r = t.regs.get? r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  simp only [callee,stage,read_put_other _ _ _ _ ok.1,
    read_put_other _ _ _ _ ok.2.1,read_put_other _ _ _ _ ok.2.2]

theorem step102 (e : Loaded c l p s) (f : At c p s t 13 102) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 102 4 .none] (callee p t) ∧
    Saved c p s (callee p t) 13 := by
  let u := stage p t 102 4
  let base := (image .send .linuxRV).adapter+p.slide
  have fu := f.toSaved.nextPC 102 4
  have atPC : u.regs.get? .PC = some (plus p.entry 102) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have atNext : u.regs.get? .nextPC = some (plus p.entry 106) := read_put _ _ _
  have target : plus p.entry 102 + sign_extend (m := 64) ((-694) : BitVec 21) = base := by
    have entry : p.entry = (image .send .linuxRV).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change p.entry + BitVec.ofNat 64 102 + (-694 : Address) = _
    rw [entry,BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm p.slide]
    rfl
  have aligned := (e.childFetch _ fu.stable 0 (by decide)).1
  have effect := callEffect u _ _ (-694) atPC atNext
    (by rw [target]; simpa [plus,base] using aligned) (zca e fu.stable)
  rw [target] at effect
  have dec : DecodedAt c p t 102 4 (.JAL (-694,r 1)) :=
    full (by decide) (by decide) (decode_d4bff0ef t (noLanding e f.stable))
  have obs : observe .send p t = some ⟨plus p.entry 102,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 102 (by decide)]
    rfl
  have dest := (read_put_other (put u .nextPC base) .x1 .nextPC (plus p.entry 106) (by decide)).trans
    (read_put u .nextPC base)
  have retired := retireAt e f.stable f.pc (by decide) dec effect dest
  exact ⟨cpuStep e (by decide) f.pc (by decide) obs retired (.nil _),
    ((fu.putReg .nextPC base (by decide)).putReg .x1 (plus p.entry 106) (by decide)).putReg
      .PC base (by decide)⟩

theorem call_linux (e : Loaded c l p s)
    (input : Send.Inputs (platform .linuxRV) ((model c).reader s) p w)
    (h : Found c p s w off next d.socket fd u)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine c p) p.ret u (Send.encodePlan p d.socket.toNat .linuxRV) t ∧
      Entered c p s w off next fd t := by
  obtain ⟨small,word⟩ := Send.socketPosition (d := d) input hit
  let v29 := update p u 80 4 .x6 40
  obtain ⟨run29,f29⟩ := step80 e h.toAt
  let v30 := update p v29 84 4 .x21 (d.socket*40)
  obtain ⟨run30,f30⟩ := step84 e f29 d.socket 40 ((updateOther p u 80 4 .x6 .x5 40 (by decide) (by decide) (by decide)).trans h.index) (updateHit p u 80 4 .x6 40 (by decide))
  let v31 := update p v30 88 2 .x21 (d.socket*40+p.arg)
  obtain ⟨run31,f31⟩ := step88 e f30 (d.socket*40) p.arg (updateHit p v29 84 4 .x21 (d.socket*40) (by decide)) ((updateOther p v29 84 4 .x21 .x9 (d.socket*40) (by decide) (by decide) (by decide)).trans ((updateOther p u 80 4 .x6 .x9 40 (by decide) (by decide) (by decide)).trans h.ctx))
  let v32 := update p v31 90 4 .x22 fd
  obtain ⟨run32,f32⟩ := step90 e f31 d.socket small (updateHit p v30 88 2 .x21 (d.socket*40+p.arg) (by decide)) fd (Option.some.inj word)
  let v33 := update p v32 94 4 .x10 (plus p.list off+24)
  obtain ⟨run33,f33⟩ := step94 e f32 (plus p.list off) ((updateOther p v31 90 4 .x22 .x20 fd (by decide) (by decide) (by decide)).trans ((updateOther p v30 88 2 .x21 .x20 (d.socket*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v29 84 4 .x21 .x20 (d.socket*40) (by decide) (by decide) (by decide)).trans ((updateOther p u 80 4 .x6 .x20 40 (by decide) (by decide) (by decide)).trans h.row))))
  let v34 := update p v33 98 2 .x11 (p.frame .send .linuxRV+112)
  obtain ⟨run34,f34⟩ := step98 e f33 _ f33.sp
  let v35 := update p v34 100 2 .x12 (p.frame .send .linuxRV+144)
  obtain ⟨run35,f35⟩ := step100 e f34 _ f34.sp
  obtain ⟨edge,save⟩ := step102 e f35
  refine ⟨callee p v35,((((((run29.append run30).append run31).append run32).append run33).append run34).append run35).append edge,⟨save,read_put _ _ _,
    (calleeOther p v35 .x2 (by decide)).trans f35.sp,
    (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _),
    ?_,?_,?_,?_,?_,?_,?_,?_,h.aligned,h.startAligned⟩⟩
  · exact (calleeOther p v35 .x10 (by decide)).trans ((updateOther p v34 100 2 .x12 .x10 (p.frame .send .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v33 98 2 .x11 .x10 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans (updateHit p v32 94 4 .x10 (plus p.list off+24) (by decide))))
  · exact (calleeOther p v35 .x11 (by decide)).trans ((updateOther p v34 100 2 .x12 .x11 (p.frame .send .linuxRV+144) (by decide) (by decide) (by decide)).trans (updateHit p v33 98 2 .x11 (p.frame .send .linuxRV+112) (by decide)))
  · exact (calleeOther p v35 .x12 (by decide)).trans (updateHit p v34 100 2 .x12 (p.frame .send .linuxRV+144) (by decide))
  · exact (calleeOther p v35 .x9 (by decide)).trans ((updateOther p v34 100 2 .x12 .x9 (p.frame .send .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v33 98 2 .x11 .x9 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v32 94 4 .x10 .x9 (plus p.list off+24) (by decide) (by decide) (by decide)).trans ((updateOther p v31 90 4 .x22 .x9 fd (by decide) (by decide) (by decide)).trans ((updateOther p v30 88 2 .x21 .x9 (d.socket*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v29 84 4 .x21 .x9 (d.socket*40) (by decide) (by decide) (by decide)).trans ((updateOther p u 80 4 .x6 .x9 40 (by decide) (by decide) (by decide)).trans h.ctx)))))))
  · exact (calleeOther p v35 .x18 (by decide)).trans ((updateOther p v34 100 2 .x12 .x18 (p.frame .send .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v33 98 2 .x11 .x18 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v32 94 4 .x10 .x18 (plus p.list off+24) (by decide) (by decide) (by decide)).trans ((updateOther p v31 90 4 .x22 .x18 fd (by decide) (by decide) (by decide)).trans ((updateOther p v30 88 2 .x21 .x18 (d.socket*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v29 84 4 .x21 .x18 (d.socket*40) (by decide) (by decide) (by decide)).trans ((updateOther p u 80 4 .x6 .x18 40 (by decide) (by decide) (by decide)).trans h.here)))))))
  · exact (calleeOther p v35 .x19 (by decide)).trans ((updateOther p v34 100 2 .x12 .x19 (p.frame .send .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v33 98 2 .x11 .x19 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v32 94 4 .x10 .x19 (plus p.list off+24) (by decide) (by decide) (by decide)).trans ((updateOther p v31 90 4 .x22 .x19 fd (by decide) (by decide) (by decide)).trans ((updateOther p v30 88 2 .x21 .x19 (d.socket*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v29 84 4 .x21 .x19 (d.socket*40) (by decide) (by decide) (by decide)).trans ((updateOther p u 80 4 .x6 .x19 40 (by decide) (by decide) (by decide)).trans h.limit)))))))
  · exact (calleeOther p v35 .x20 (by decide)).trans ((updateOther p v34 100 2 .x12 .x20 (p.frame .send .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v33 98 2 .x11 .x20 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v32 94 4 .x10 .x20 (plus p.list off+24) (by decide) (by decide) (by decide)).trans ((updateOther p v31 90 4 .x22 .x20 fd (by decide) (by decide) (by decide)).trans ((updateOther p v30 88 2 .x21 .x20 (d.socket*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v29 84 4 .x21 .x20 (d.socket*40) (by decide) (by decide) (by decide)).trans ((updateOther p u 80 4 .x6 .x20 40 (by decide) (by decide) (by decide)).trans h.row)))))))
  · exact (calleeOther p v35 .x22 (by decide)).trans ((updateOther p v34 100 2 .x12 .x22 (p.frame .send .linuxRV+144) (by decide) (by decide) (by decide)).trans ((updateOther p v33 98 2 .x11 .x22 (p.frame .send .linuxRV+112) (by decide) (by decide) (by decide)).trans ((updateOther p v32 94 4 .x10 .x22 (plus p.list off+24) (by decide) (by decide) (by decide)).trans (updateHit p v31 90 4 .x22 fd (by decide)))))

end Quic.ShellUDP.RISCV64.SendProof
