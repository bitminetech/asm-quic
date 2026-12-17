import Proofs.QuicShellBindRISCV64Encode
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

open Quic.ShellSockaddr (nativeLength)
theorem step198 (e : Loaded c l p s) (f : At c p s t 13 198)
    (src : t.regs.get? .x2 = some (p.frame .bind .linuxRV)) (value : Word)
    (word : Holds t (plus c.stack 144) value) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 198 2 (.frame .read 144 8)]
      (update p t 198 2 .x12 value) ∧
    At c p s (update p t 198 2 .x12 value) 13 200 := by
  refine regStep e f (by decide) (by decide) (decoded198 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 198 2
    have fu := f.toSaved.nextPC 198 2
    have src' := read2 u _ ((read_put_other _ .nextPC .x2 _ (by decide)).trans src)
    change (execute_LOAD 144 (r 2) (r 12) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write12 u value)
    change (vmem_read (r 2) (144#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · exact e.restore _ fu.stable 144 (by decide) (by decide) value word
    · exact alignedOffset _ _ (stackAlign e.geometry) (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 198 (by decide)]
    change (do let x ← t.regs.get? .x2
               pure (⟨plus p.entry 198,2,[(.read,x+144,8)]⟩ : Event)) = _
    rw [src]
    rfl

open Quic.ShellBind (Report)
variable {r : Report}

theorem args_attach_linux (e : Loaded c l p s)
    (h : Encoded c p s w r fd u) :
    ∃ t, Segment (engine c p env) p.ret u
        [cpu .bind .linuxRV p 198 2 (.frame .read 144 8),cpu .bind .linuxRV p 200 2 .none,cpu .bind .linuxRV p 202 2 .none,cpu .bind .linuxRV p 204 4 .none] t ∧
      Positioned c p s t 208 r (some fd) ∧
      Ready c p t .kernel (.provider (ShellBind.bind .linux fd w.address)) := by
  have g := e.geometry
  have sz := requestSize .linux w.address
  have sizes : (requestData .linux w.address).length = 16 ∨ (requestData .linux w.address).length = 28 := by
    rw [sz];cases w.address.family <;> decide
  have room : inside (p.stack .bind .linuxRV) (addr .linuxRV p) (requestData .linux w.address).length := by
    have fit := Bind.outputRoom g
    exact ⟨fit.1,Nat.le_trans (Nat.add_le_add_left (by omega) _) fit.2⟩
  let v74 := update p u 198 2 .x12 (BitVec.ofNat 64 (nativeLength w.address.family))
  obtain ⟨run74,f74⟩ := step198 (env := env) e h.toAt h.sp _ h.size
  let v75 := update p v74 200 2 .x10 fd
  obtain ⟨run75,f75⟩ := step200 (env := env) e f74 fd ((updateOther p u 198 2 .x12 .x20 (BitVec.ofNat 64 (nativeLength w.address.family)) (by decide) (by decide) (by decide)).trans (h.handle fd rfl))
  let v76 := update p v75 202 2 .x11 (addr .linuxRV p)
  obtain ⟨run76,f76⟩ := step202 (env := env) e f75 _ ((updateOther p v74 200 2 .x10 .x2 fd (by decide) (by decide) (by decide)).trans ((updateOther p u 198 2 .x12 .x2 (BitVec.ofNat 64 (nativeLength w.address.family)) (by decide) (by decide) (by decide)).trans h.sp))
  let v77 := update p v76 204 4 .x17 200
  obtain ⟨run77,f77⟩ := step204 (env := env) e f76
  have r9 := ((updateOther p v76 204 4 .x17 .x9 200 (by decide) (by decide) (by decide)).trans ((updateOther p v75 202 2 .x11 .x9 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v74 200 2 .x10 .x9 fd (by decide) (by decide) (by decide)).trans ((updateOther p u 198 2 .x12 .x9 (BitVec.ofNat 64 (nativeLength w.address.family)) (by decide) (by decide) (by decide)).trans h.ctx))))
  have r18 := ((updateOther p v76 204 4 .x17 .x18 200 (by decide) (by decide) (by decide)).trans ((updateOther p v75 202 2 .x11 .x18 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v74 200 2 .x10 .x18 fd (by decide) (by decide) (by decide)).trans ((updateOther p u 198 2 .x12 .x18 (BitVec.ofNat 64 (nativeLength w.address.family)) (by decide) (by decide) (by decide)).trans h.input))))
  have r19 := ((updateOther p v76 204 4 .x17 .x19 200 (by decide) (by decide) (by decide)).trans ((updateOther p v75 202 2 .x11 .x19 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v74 200 2 .x10 .x19 fd (by decide) (by decide) (by decide)).trans ((updateOther p u 198 2 .x12 .x19 (BitVec.ofNat 64 (nativeLength w.address.family)) (by decide) (by decide) (by decide)).trans h.output))))
  have r20 := ((updateOther p v76 204 4 .x17 .x20 200 (by decide) (by decide) (by decide)).trans ((updateOther p v75 202 2 .x11 .x20 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v74 200 2 .x10 .x20 fd (by decide) (by decide) (by decide)).trans ((updateOther p u 198 2 .x12 .x20 (BitVec.ofNat 64 (nativeLength w.address.family)) (by decide) (by decide) (by decide)).trans (h.handle fd rfl)))))
  have r12 := ((updateOther p v76 204 4 .x17 .x12 200 (by decide) (by decide) (by decide)).trans ((updateOther p v75 202 2 .x11 .x12 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v74 200 2 .x10 .x12 fd (by decide) (by decide) (by decide)).trans (updateHit p u 198 2 .x12 (BitVec.ofNat 64 (nativeLength w.address.family)) (by decide)))))
  have r10 := ((updateOther p v76 204 4 .x17 .x10 200 (by decide) (by decide) (by decide)).trans ((updateOther p v75 202 2 .x11 .x10 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans (updateHit p v74 200 2 .x10 fd (by decide))))
  have r11 := ((updateOther p v76 204 4 .x17 .x11 200 (by decide) (by decide) (by decide)).trans (updateHit p v75 202 2 .x11 (addr .linuxRV p) (by decide)))
  have r17 := (updateHit p v76 204 4 .x17 200 (by decide))
  have pos : Positioned c p s v77 208 r (some fd) := by
    refine ⟨f77,r9,r18,r19,?_,h.draft⟩
    intro f hf
    cases hf
    exact r20
  refine ⟨v77,(((run74.append run75).append run76).append run77),pos,prepare e pos rfl rfl ?_ ?_⟩
  · simp only [Defined,ShellBind.bind]
    erw [r17,r10,r11,r12];simp
  · simp only [Arguments,ShellBind.bind,args]
    erw [r17,r10,r11,r12]
    exact ⟨⟨rfl,rfl⟩,rfl,rfl,congrArg (BitVec.ofNat 64) sz.symm,sizes,room,h.dest⟩

theorem args_name_linux (e : Loaded c l p s)
    (w : Input) (h : Positioned c p s u 226 r (some fd))
    (value : intAt c u (lenPtr .linuxRV p) = 32) :
    ∃ t, Segment (engine c p env) p.ret u
        [cpu .bind .linuxRV p 226 2 .none,cpu .bind .linuxRV p 228 2 .none,cpu .bind .linuxRV p 230 2 .none,cpu .bind .linuxRV p 232 4 .none] t ∧
      Positioned c p s t 236 r (some fd) ∧
      Ready c p t .kernel (.provider (.name fd w.address.family 32)) := by
  have g := e.geometry
  let v84 := update p u 226 2 .x10 fd
  obtain ⟨run84,f84⟩ := step226 (env := env) e h.toAt fd (h.handle fd rfl)
  let v85 := update p v84 228 2 .x11 (addr .linuxRV p)
  obtain ⟨run85,f85⟩ := step228 (env := env) e f84 _ ((updateOther p u 226 2 .x10 .x2 fd (by decide) (by decide) (by decide)).trans h.sp)
  let v86 := update p v85 230 2 .x12 (lenPtr .linuxRV p)
  obtain ⟨run86,f86⟩ := step230 (env := env) e f85 _ ((updateOther p v84 228 2 .x11 .x2 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p u 226 2 .x10 .x2 fd (by decide) (by decide) (by decide)).trans h.sp))
  let v87 := update p v86 232 4 .x17 204
  obtain ⟨run87,f87⟩ := step232 (env := env) e f86
  have r9 := ((updateOther p v86 232 4 .x17 .x9 204 (by decide) (by decide) (by decide)).trans ((updateOther p v85 230 2 .x12 .x9 (lenPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v84 228 2 .x11 .x9 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p u 226 2 .x10 .x9 fd (by decide) (by decide) (by decide)).trans h.ctx))))
  have r18 := ((updateOther p v86 232 4 .x17 .x18 204 (by decide) (by decide) (by decide)).trans ((updateOther p v85 230 2 .x12 .x18 (lenPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v84 228 2 .x11 .x18 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p u 226 2 .x10 .x18 fd (by decide) (by decide) (by decide)).trans h.input))))
  have r19 := ((updateOther p v86 232 4 .x17 .x19 204 (by decide) (by decide) (by decide)).trans ((updateOther p v85 230 2 .x12 .x19 (lenPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v84 228 2 .x11 .x19 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p u 226 2 .x10 .x19 fd (by decide) (by decide) (by decide)).trans h.output))))
  have r20 := ((updateOther p v86 232 4 .x17 .x20 204 (by decide) (by decide) (by decide)).trans ((updateOther p v85 230 2 .x12 .x20 (lenPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v84 228 2 .x11 .x20 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p u 226 2 .x10 .x20 fd (by decide) (by decide) (by decide)).trans (h.handle fd rfl)))))
  have r10 := ((updateOther p v86 232 4 .x17 .x10 204 (by decide) (by decide) (by decide)).trans ((updateOther p v85 230 2 .x12 .x10 (lenPtr .linuxRV p) (by decide) (by decide) (by decide)).trans ((updateOther p v84 228 2 .x11 .x10 (addr .linuxRV p) (by decide) (by decide) (by decide)).trans (updateHit p u 226 2 .x10 fd (by decide)))))
  have r11 := ((updateOther p v86 232 4 .x17 .x11 204 (by decide) (by decide) (by decide)).trans ((updateOther p v85 230 2 .x12 .x11 (lenPtr .linuxRV p) (by decide) (by decide) (by decide)).trans (updateHit p v84 228 2 .x11 (addr .linuxRV p) (by decide))))
  have r12 := ((updateOther p v86 232 4 .x17 .x12 204 (by decide) (by decide) (by decide)).trans (updateHit p v85 230 2 .x12 (lenPtr .linuxRV p) (by decide)))
  have r17 := (updateHit p v86 232 4 .x17 204 (by decide))
  have pos : Positioned c p s v87 236 r (some fd) := by
    refine ⟨f87,r9,r18,r19,?_,h.draft⟩
    intro f hf
    cases hf
    exact r20
  refine ⟨v87,(((run84.append run85).append run86).append run87),pos,prepare e pos rfl rfl ?_ ?_⟩
  · simp only [Defined,ShellBind.bind]
    erw [r17,r10,r11,r12];simp
  · simp only [Arguments,ShellBind.bind,args]
    erw [r17,r10,r11,r12]
    exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,True.intro,value,Bind.outputRoom g,g.room 144 4 (by decide) (by decide)⟩


end Quic.ShellUDP.Bind.RISCV64.BindProof
