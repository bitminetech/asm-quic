import Proofs.QuicShellBindRISCV64Stage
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

def publishCallee (p : Key) (t : RAMMachine) :=
  let base := ShellAddress.Registered.linkedEntry .linuxRV+p.slide
  put (put (put (stage p t 274 4) .nextPC base) .x1 (plus p.entry 278)) .PC base

theorem publishCalleeOther (p : Key) (t : RAMMachine) (r : Register)
    (ok : r ∉ [Register.PC,.nextPC,.x1]) :
    (publishCallee p t).regs.get? r = t.regs.get? r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  simp only [publishCallee,stage,read_put_other _ _ _ _ ok.1,
    read_put_other _ _ _ _ ok.2.1,read_put_other _ _ _ _ ok.2.2]

theorem step274 (e : Loaded c l p s) (f : At c p s t 13 274) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 274 4 .none] (publishCallee p t) ∧
    Saved c p s (publishCallee p t) 13 := by
  let u := stage p t 274 4
  let base := ShellAddress.Registered.linkedEntry .linuxRV+p.slide
  have fu := f.toSaved.nextPC 274 4
  have atPC : u.regs.get? .PC = some (plus p.entry 274) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have atNext : u.regs.get? .nextPC = some (plus p.entry 278) := read_put _ _ _
  have target : plus p.entry 274 + sign_extend (m := 64) ((-434) : BitVec 21) = base := by
    have entry : p.entry = (image .bind .linuxRV).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change p.entry + BitVec.ofNat 64 274 + (-434 : Address) = _
    rw [entry,BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm p.slide]
    rfl
  have aligned := (e.decodeFetch _ fu.stable 0 (by decide)).1
  have effect := callEffect u _ _ (-434) atPC atNext
    (by rw [target]; simpa [plus,base] using aligned) (zca e fu.stable)
  rw [target] at effect
  have dec := decoded274 e f
  have obs : observe .bind p t = some ⟨plus p.entry 274,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 274 (by decide)]
    rfl
  have dest := (read_put_other (put u .nextPC base) .x1 .nextPC (plus p.entry 278) (by decide)).trans
    (read_put u .nextPC base)
  have retired := retireAt e f.stable f.pc (by decide) dec effect dest
  exact ⟨cpuStep e (by decide) f.pc (by decide) obs retired (.nil _),
    ((fu.putReg .nextPC base (by decide)).putReg .x1 (plus p.entry 278) (by decide)).putReg
      .PC base (by decide)⟩

theorem call_publish_linux (e : Loaded c l p s)
    (h : RowReady c p s u w env fd 268) :
    ∃ t, Segment (engine c p env) p.ret u
      [cpu .bind .linuxRV p 268 4 .none,cpu .bind .linuxRV p 272 2 .none,cpu .bind .linuxRV p 274 4 .none] t ∧
      DecoderEntry c p s w env (some w.sockets.length) t ∧
      Row p ((model c).reader s) ((model c).reader t) w fd ∧
      t.regs.get? .x9 = some p.arg ∧ t.regs.get? .x19 = some p.list := by
  have ok : fitsSlot (some w.sockets.length) := by
    intro i hi;cases hi;exact h.row.room
  let v98 := update p u 268 4 .x11 (decodeBuffers .linuxRV p (some w.sockets.length)).output
  obtain ⟨run98,f98⟩ := step268 (env := env) e h.toAt _ h.slot
  let v99 := update p v98 272 2 .x10 (addr .linuxRV p)
  obtain ⟨run99,f99⟩ := step272 (env := env) e f98 _ ((updateOther p u 268 4 .x11 .x2 (decodeBuffers .linuxRV p (some w.sockets.length)).output (by decide) (by decide) (by decide)).trans h.sp)
  obtain ⟨call,saved⟩ := step274 (env := env) e f99
  refine ⟨_,(run98.append run99).append call,⟨saved,read_put _ _ _,?_,?_,?_,?_,h.data,ok⟩,h.row,?_,?_⟩
  · exact (publishCalleeOther p v99 .x2 (by decide)).trans ((updateOther p v98 272 2 .x10 .x2 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p u 268 4 .x11 .x2 (decodeBuffers .linuxRV p (some w.sockets.length)).output (by decide) (by decide) (by decide)).trans h.sp))
  · exact (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _)
  · exact (publishCalleeOther p v99 .x10 (by decide)).trans (updateHit p v98 272 2 .x10 (addr .linuxRV p) (by decide))
  · exact (publishCalleeOther p v99 .x11 (by decide)).trans ((updateOther p v98 272 2 .x10 .x11 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans (updateHit p u 268 4 .x11 (decodeBuffers .linuxRV p (some w.sockets.length)).output (by decide)))
  · exact (publishCalleeOther p v99 .x9 (by decide)).trans ((updateOther p v98 272 2 .x10 .x9 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p u 268 4 .x11 .x9 (decodeBuffers .linuxRV p (some w.sockets.length)).output (by decide) (by decide) (by decide)).trans h.ctx))
  · exact (publishCalleeOther p v99 .x19 (by decide)).trans ((updateOther p v98 272 2 .x10 .x19 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p u 268 4 .x11 .x19 (decodeBuffers .linuxRV p (some w.sockets.length)).output (by decide) (by decide) (by decide)).trans h.output))

def copyCallee (p : Key) (t : RAMMachine) :=
  let base := ShellAddress.Registered.linkedEntry .linuxRV+p.slide
  put (put (put (stage p t 298 4) .nextPC base) .x1 (plus p.entry 302)) .PC base

theorem copyCalleeOther (p : Key) (t : RAMMachine) (r : Register)
    (ok : r ∉ [Register.PC,.nextPC,.x1]) :
    (copyCallee p t).regs.get? r = t.regs.get? r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  simp only [copyCallee,stage,read_put_other _ _ _ _ ok.1,
    read_put_other _ _ _ _ ok.2.1,read_put_other _ _ _ _ ok.2.2]

theorem step298 (e : Loaded c l p s) (f : At c p s t 13 298) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 298 4 .none] (copyCallee p t) ∧
    Saved c p s (copyCallee p t) 13 := by
  let u := stage p t 298 4
  let base := ShellAddress.Registered.linkedEntry .linuxRV+p.slide
  have fu := f.toSaved.nextPC 298 4
  have atPC : u.regs.get? .PC = some (plus p.entry 298) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have atNext : u.regs.get? .nextPC = some (plus p.entry 302) := read_put _ _ _
  have target : plus p.entry 298 + sign_extend (m := 64) ((-458) : BitVec 21) = base := by
    have entry : p.entry = (image .bind .linuxRV).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change p.entry + BitVec.ofNat 64 298 + (-458 : Address) = _
    rw [entry,BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm p.slide]
    rfl
  have aligned := (e.decodeFetch _ fu.stable 0 (by decide)).1
  have effect := callEffect u _ _ (-458) atPC atNext
    (by rw [target]; simpa [plus,base] using aligned) (zca e fu.stable)
  rw [target] at effect
  have dec := decoded298 e f
  have obs : observe .bind p t = some ⟨plus p.entry 298,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 298 (by decide)]
    rfl
  have dest := (read_put_other (put u .nextPC base) .x1 .nextPC (plus p.entry 302) (by decide)).trans
    (read_put u .nextPC base)
  have retired := retireAt e f.stable f.pc (by decide) dec effect dest
  exact ⟨cpuStep e (by decide) f.pc (by decide) obs retired (.nil _),
    ((fu.putReg .nextPC base (by decide)).putReg .x1 (plus p.entry 302) (by decide)).putReg
      .PC base (by decide)⟩

theorem call_copy_linux (e : Loaded c l p s)
    (h : IndexReady c p s u w env fd 292) :
    ∃ t, Segment (engine c p env) p.ret u
      [cpu .bind .linuxRV p 292 4 .none,cpu .bind .linuxRV p 296 2 .none,cpu .bind .linuxRV p 298 4 .none] t ∧
      DecoderEntry c p s w env none t ∧
      Committed p ((model c).reader s) ((model c).reader t) w env fd := by
  have ok : fitsSlot none := by
    intro i hi;cases hi
  let v105 := update p u 292 4 .x11 (decodeBuffers .linuxRV p none).output
  obtain ⟨run105,f105⟩ := step292 (env := env) e h.toAt _ h.output
  let v106 := update p v105 296 2 .x10 (addr .linuxRV p)
  obtain ⟨run106,f106⟩ := step296 (env := env) e f105 _ ((updateOther p u 292 4 .x11 .x2 (decodeBuffers .linuxRV p none).output (by decide) (by decide) (by decide)).trans h.sp)
  obtain ⟨call,saved⟩ := step298 (env := env) e f106
  refine ⟨_,(run105.append run106).append call,⟨saved,read_put _ _ _,?_,?_,?_,?_,h.data,ok⟩,h.row⟩
  · exact (copyCalleeOther p v106 .x2 (by decide)).trans ((updateOther p v105 296 2 .x10 .x2 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p u 292 4 .x11 .x2 (decodeBuffers .linuxRV p none).output (by decide) (by decide) (by decide)).trans h.sp))
  · exact (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _)
  · exact (copyCalleeOther p v106 .x10 (by decide)).trans (updateHit p v105 296 2 .x10 (addr .linuxRV p) (by decide))
  · exact (copyCalleeOther p v106 .x11 (by decide)).trans ((updateOther p v105 296 2 .x10 .x11 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans (updateHit p u 292 4 .x11 (decodeBuffers .linuxRV p none).output (by decide)))


end Quic.ShellUDP.Bind.RISCV64.BindProof
