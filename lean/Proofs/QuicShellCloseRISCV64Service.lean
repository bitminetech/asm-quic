import Proofs.QuicShellCloseRISCV64Decode
import Expected.QuicShellCloseRISCV64Engine
import Proofs.QuicHeapAllocRegion

noncomputable section
namespace Quic.ShellClose.RISCV64
open Quic.Baseline
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address

set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

variable {p : Key} {s : RAMMachine} {fd : Word}

theorem callStep
    (pc : s.regs.get? .PC = some (plus p.entry 50))
    (fetchPC : (fetch ()).run s = .ok (.F_Base 0x73) s)
    (mode : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (nr : s.regs.get? .x17 = some 57) (arg : s.regs.get? .x10 = some fd) :
    (engine p).step s = some (.native (some ⟨plus p.entry 50,4,[]⟩) (.close fd)) := by
  change advance p s = _
  simp only [advance,pc,Option.bind_some,Option.bind_eq_bind,
    ↓reduceIte,service,fetchPC,decode50 s mode,nr,arg]
  rfl

theorem resumeFacts (p : Key) (s : RAMMachine) (v : Word) :
    let t := resume p s v
    t.regs.get? .PC = some (plus p.entry 54) ∧
    t.regs.get? .x10 = some v ∧ t.mem = s.mem ∧
    ∀ r ∉ [Register.x10,.PC,.nextPC], t.regs.get? r = s.regs.get? r := by
  refine ⟨read_put _ _ _,?_,rfl,?_⟩
  · exact (read_put_other _ .PC .x10 _ (by decide)).trans
      ((read_put_other _ .nextPC .x10 _ (by decide)).trans (read_put _ _ _))
  · intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact (read_put_other _ .PC r _ h.2.1).trans
      ((read_put_other _ .nextPC r _ h.2.2).trans (read_put_other _ .x10 r _ h.1))

theorem invoke {xs post} (g : Geometry .linuxRV p)
    (pc : s.regs.get? .PC = some (plus p.entry 50))
    (fetchPC : (fetch ()).run s = .ok (.F_Base 0x73) s)
    (mode : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (user : s.regs.get? .cur_privilege = some .User)
    (nr : s.regs.get? .x17 = some 57) (arg : s.regs.get? .x10 = some fd)
    (valid : fd.toNat < 2^31)
    (next : ∀ v, Allowed .linux v →
      Executes .linux (engine p) p.ret (resume p s v) xs (fun vs z => post (v::vs) z)) :
    Executes .linux (engine p) p.ret s (trap p 50 4 fd :: xs) post := by
  apply Executes.invoke _ (callStep pc fetchPC mode nr arg)
    ⟨pc,user,nr,fd,arg,rfl,valid⟩ (fun v _ => ⟨_,rfl⟩)
  · intro v ok u reply
    change u = resume p s v at reply
    exact reply.symm ▸ next v ok
  · intro h
    have eq := Option.some.inj (pc.symm.trans h)
    apply g.returns
    left
    rw [← eq]
    have fit : 50+4 ≤ (p.body .linuxRV).size := by change 50+4 ≤ 104; decide
    have n := Quic.HeapAlloc.Registered.offset_nat g.code fit (by decide)
    change (plus p.entry 50).toNat = p.entry.toNat + 50 at n
    change p.entry.toNat ≤ _ ∧ _ < p.entry.toNat + (p.body .linuxRV).size
    rw [n]
    omega

end Quic.ShellClose.RISCV64
