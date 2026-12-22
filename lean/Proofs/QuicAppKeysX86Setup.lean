import Proofs.QuicAppKeysX86InstallCall
import Proofs.QuicAppKeysX86NextCall
namespace Quic.AppKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.AppKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

theorem Resident.move (r : Resident base s t) (mem : u.mem = t.mem)
    (live : u.ms = t.ms) (df : u.flags.df = t.flags.df) (owner : u.regs.rbx = t.regs.rbx)
    (block : tls u = tls t) : Resident base s u := by
  refine ⟨live.trans r.live,df.trans r.df,?_,owner.trans r.owner,block.trans r.block,?_⟩
  · unfold saved
    rw [mem]
    exact r.stack
  · rw [mem]
    exact r.frame

theorem exactCall (w : Cpu) (displacement dst ret slot : Val) (live : w.ms = none)
    (ok : canonical dst = true) (target : w.rip+5#64+displacement = dst)
    (link : w.rip+5#64 = ret) (push : w.regs.rsp-8 = slot) :
    step ⟨.call (.rel displacement),5⟩ w =
      {w with regs := {w.regs with rsp := slot},rip := dst,mem := w.mem.writeSize .q slot ret} := by
  rw [call_effect w displacement live (by rw [target];exact ok),target,link]
  change {w with regs := {w.regs with rsp := w.regs.rsp - 8},rip := dst,mem := w.mem.writeSize .q (w.regs.rsp - 8) ret} = _
  rw [push]

def startLog (base sp : Val) := saveLog base sp 6 ++ [⟨base+10,4,[]⟩]

theorem initial (e : Entry base s) :
    ∃ t, Path base s (startLog base s.regs.rsp) t ∧ Resumed base s t 14 ∧
      Stable (bottom s) 1808 s.mem.read t.mem.read := by
  have r := start e
  have code := r.image e
  let a := afterPush .currentUnix s 6
  have pc : a.rip = base+10 := by
    change s.rip+10 = _
    rw [e.pc]
  have path := single10 (s:=a) code pc r.live
  let b := op10 a
  refine ⟨b,(savePath e 6 (by decide)).trans path,
    ⟨⟨r.live,r.df,r.stack,r.owner,r.block,r.frame⟩,?_,?_⟩,?_⟩
  · change a.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  · change s.regs.rsp-48-40 = _
    rw [BitVec.sub_sub];rfl
  · intro x f
    apply prologueAway e 6 (by decide)
    have := e.stackLower
    unfold within at f
    rw [bottomNat e] at f
    unfold outside
    omega

def clientLog (base sp : Val) : List Event :=
  [⟨base+14,7,[]⟩,⟨base+21,7,[]⟩,⟨base+28,5,[]⟩,⟨base+33,7,[]⟩,⟨base+40,5,[(.write,sp-88-8,8)]⟩]

theorem clientEdge (e : Entry base s) (h : Resident base s t)
    (stack : t.regs.rsp = s.regs.rsp-88) (atCall : t.rip = base+40)
    (args : Quic.DeriveSecret.X86_64.pointers t = derive (pointers base s) .client) :
    ∃ u, Path base t [⟨base+40,5,[(.write,s.regs.rsp-88-8,8)]⟩] u ∧
      Stable (bottom s) 1808 t.mem.read u.mem.read ∧ Ready base s u .client 45 := by
  have code := h.image e
  have push : t.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {t with regs := {t.regs with rsp := spillAddress s 12}, rip := secretPC base, mem := t.mem.writeSize .q (spillAddress s 12) (base+45)}
  have call : step ⟨.call (.rel (-605)),5⟩ t = out := by
    have link : t.rip+5#64 = base+45 := by rw [atCall,BitVec.add_assoc];rfl
    have target : t.rip+5#64+(-605) = secretPC base := by
      rw [link,secretPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    exact exactCall t (-605) _ _ _ h.live e.secretValid target link push
  have edge := one (s:=t) (off:=40) code (by decide +kernel) atCall h.live dec40 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,edge,
    pushStable (u:=out) (t:=t) (ret:=base+45) e rfl,
    ⟨h.store (u:=out) e (base+45) rfl h.live h.df h.owner h.block,
      rfl,read_write_word t.mem (spillAddress s 12) (base+45),by decide⟩,rfl,?_⟩
  exact args

theorem keep14 (t : Cpu) :
    (op14 t).regs.rsp = t.regs.rsp ∧ (op14 t).regs.rbx = t.regs.rbx ∧ tls (op14 t) = tls t :=
  ⟨rfl,rfl,rfl⟩

theorem keep21 (t : Cpu) :
    (op21 t).regs.rsp = t.regs.rsp ∧ (op21 t).regs.rbx = t.regs.rbx ∧ tls (op21 t) = tls t :=
  ⟨rfl,rfl,rfl⟩

theorem clientStart (e : Entry base s) (r : Resumed base s t 14) :
    ∃ u, Path base t [⟨base+14,7,[]⟩,⟨base+21,7,[]⟩] u ∧ u.mem = t.mem ∧
      Resumed base s u 28 ∧ u.regs.rdi = tls s+184 ∧
      u.regs.rsi = literal (pointers base s) .client := by
  obtain ⟨h,pc,sp⟩ := r
  have code := h.image e
  let v14 := t
  have pc14 : v14.rip = base+14 := pc
  have p14 := single14 (s:=v14) code pc14 h.live
  let v21 := op14 v14
  have pc21 : v21.rip = base+21 := by
    change v14.rip+7 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p21 := single21 (s:=v21) code pc21 h.live
  let v28 := op21 v21
  have pc28 : v28.rip = base+28 := by
    change v21.rip+7 = _
    rw [pc21,BitVec.add_assoc];rfl
  refine ⟨v28,p14.trans p21,rfl,⟨h.move rfl rfl rfl
    ((keep21 v21).2.1.trans (keep14 t).2.1) ((keep21 v21).2.2.trans (keep14 t).2.2),
    pc28,(keep21 v21).1.trans ((keep14 t).1.trans sp)⟩,?_,?_⟩
  · change tls t+184 = _
    rw [h.block]
  · change v21.rip+7+18284 = _
    rw [pc21]
    simp only [literal,pointers,Side.src,atByte,BitVec.add_assoc] <;> rfl

theorem clientPath (e : Entry base s) (r : Resumed base s t 14) :
    ∃ u, Path base t (clientLog base s.regs.rsp) u ∧
      Stable (bottom s) 1808 t.mem.read u.mem.read ∧ Ready base s u .client 45 := by
  obtain ⟨v28,head,mem,⟨h,pc28,sp⟩,secret,label⟩ := clientStart e r
  have code := h.image e
  have p28 := single28 (s:=v28) code pc28 h.live
  let v33 := op28 v28
  have pc33 : v33.rip = base+33 := by
    change v28.rip+5 = _
    rw [pc28,offset,BitVec.add_assoc];rfl
  have p33 := single33 (s:=v33) code pc33 h.live
  let w := op33 v33
  have atCall : w.rip = base+40 := by
    change v33.rip+7 = _
    rw [pc33,BitVec.add_assoc];rfl
  have stack : w.regs.rsp = s.regs.rsp-88 := sp
  have resident : Resident base s w := h.move rfl rfl rfl rfl rfl
  have args : Quic.DeriveSecret.X86_64.pointers w = derive (pointers base s) .client := by
    change Quic.DeriveSecret.Args.mk (tls v28) v28.regs.rdi v28.regs.rsi 12 (v28.regs.rbx+1832) = _
    rw [h.block,h.owner,secret,label];rfl
  obtain ⟨out,edge,stable,ready⟩ := clientEdge e resident stack atCall args
  have eq : w.mem = t.mem := mem
  rw [eq] at stable
  exact ⟨out,head.trans (p28.trans (p33.trans edge)),stable,ready⟩

def serverLog (base sp : Val) : List Event :=
  [⟨base+45,7,[]⟩,⟨base+52,7,[]⟩,⟨base+59,5,[]⟩,⟨base+64,7,[]⟩,⟨base+71,5,[(.write,sp-88-8,8)]⟩]

theorem serverEdge (e : Entry base s) (h : Resident base s t)
    (stack : t.regs.rsp = s.regs.rsp-88) (atCall : t.rip = base+71)
    (args : Quic.DeriveSecret.X86_64.pointers t = derive (pointers base s) .server) :
    ∃ u, Path base t [⟨base+71,5,[(.write,s.regs.rsp-88-8,8)]⟩] u ∧
      Stable (bottom s) 1808 t.mem.read u.mem.read ∧ Ready base s u .server 76 := by
  have code := h.image e
  have push : t.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {t with regs := {t.regs with rsp := spillAddress s 12}, rip := secretPC base, mem := t.mem.writeSize .q (spillAddress s 12) (base+76)}
  have call : step ⟨.call (.rel (-636)),5⟩ t = out := by
    have link : t.rip+5#64 = base+76 := by rw [atCall,BitVec.add_assoc];rfl
    have target : t.rip+5#64+(-636) = secretPC base := by
      rw [link,secretPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    exact exactCall t (-636) _ _ _ h.live e.secretValid target link push
  have edge := one (s:=t) (off:=71) code (by decide +kernel) atCall h.live dec71 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,edge,
    pushStable (u:=out) (t:=t) (ret:=base+76) e rfl,
    ⟨h.store (u:=out) e (base+76) rfl h.live h.df h.owner h.block,
      rfl,read_write_word t.mem (spillAddress s 12) (base+76),by decide⟩,rfl,?_⟩
  exact args

theorem keep45 (t : Cpu) :
    (op45 t).regs.rsp = t.regs.rsp ∧ (op45 t).regs.rbx = t.regs.rbx ∧ tls (op45 t) = tls t :=
  ⟨rfl,rfl,rfl⟩

theorem keep52 (t : Cpu) :
    (op52 t).regs.rsp = t.regs.rsp ∧ (op52 t).regs.rbx = t.regs.rbx ∧ tls (op52 t) = tls t :=
  ⟨rfl,rfl,rfl⟩

theorem serverStart (e : Entry base s) (r : Resumed base s t 45) :
    ∃ u, Path base t [⟨base+45,7,[]⟩,⟨base+52,7,[]⟩] u ∧ u.mem = t.mem ∧
      Resumed base s u 59 ∧ u.regs.rdi = tls s+184 ∧
      u.regs.rsi = literal (pointers base s) .server := by
  obtain ⟨h,pc,sp⟩ := r
  have code := h.image e
  let v45 := t
  have pc45 : v45.rip = base+45 := pc
  have p45 := single45 (s:=v45) code pc45 h.live
  let v52 := op45 v45
  have pc52 : v52.rip = base+52 := by
    change v45.rip+7 = _
    rw [pc45,BitVec.add_assoc];rfl
  have p52 := single52 (s:=v52) code pc52 h.live
  let v59 := op52 v52
  have pc59 : v59.rip = base+59 := by
    change v52.rip+7 = _
    rw [pc52,BitVec.add_assoc];rfl
  refine ⟨v59,p45.trans p52,rfl,⟨h.move rfl rfl rfl
    ((keep52 v52).2.1.trans (keep45 t).2.1) ((keep52 v52).2.2.trans (keep45 t).2.2),
    pc59,(keep52 v52).1.trans ((keep45 t).1.trans sp)⟩,?_,?_⟩
  · change tls t+184 = _
    rw [h.block]
  · change v52.rip+7+18265 = _
    rw [pc52]
    simp only [literal,pointers,Side.src,atByte,BitVec.add_assoc] <;> rfl

theorem serverPath (e : Entry base s) (r : Resumed base s t 45) :
    ∃ u, Path base t (serverLog base s.regs.rsp) u ∧
      Stable (bottom s) 1808 t.mem.read u.mem.read ∧ Ready base s u .server 76 := by
  obtain ⟨v59,head,mem,⟨h,pc59,sp⟩,secret,label⟩ := serverStart e r
  have code := h.image e
  have p59 := single59 (s:=v59) code pc59 h.live
  let v64 := op59 v59
  have pc64 : v64.rip = base+64 := by
    change v59.rip+5 = _
    rw [pc59,offset,BitVec.add_assoc];rfl
  have p64 := single64 (s:=v64) code pc64 h.live
  let w := op64 v64
  have atCall : w.rip = base+71 := by
    change v64.rip+7 = _
    rw [pc64,BitVec.add_assoc];rfl
  have stack : w.regs.rsp = s.regs.rsp-88 := sp
  have resident : Resident base s w := h.move rfl rfl rfl rfl rfl
  have args : Quic.DeriveSecret.X86_64.pointers w = derive (pointers base s) .server := by
    change Quic.DeriveSecret.Args.mk (tls v59) v59.regs.rdi v59.regs.rsi 12 (v59.regs.rbx+1864) = _
    rw [h.block,h.owner,secret,label];rfl
  obtain ⟨out,edge,stable,ready⟩ := serverEdge e resident stack atCall args
  have eq : w.mem = t.mem := mem
  rw [eq] at stable
  exact ⟨out,head.trans (p59.trans (p64.trans edge)),stable,ready⟩

def installLog (base sp : Val) : List Event :=
  [⟨base+76,5,[]⟩,⟨base+81,7,[]⟩,⟨base+88,7,[]⟩,⟨base+95,5,[(.write,sp-88-8,8)]⟩]

theorem installPath (e : Entry base s) (r : Resumed base s t 76) :
    ∃ u, Path base t (installLog base s.regs.rsp) u ∧
      Stable (bottom s) 1808 t.mem.read u.mem.read ∧ ReadyInstall base s u := by
  obtain ⟨h,pc,sp⟩ := r
  have code := h.image e
  let v76 := t
  have pc76 : v76.rip = base+76 := pc
  have p76 := single76 (s:=v76) code pc76 h.live
  let v81 := op76 v76
  have pc81 : v81.rip = base+81 := by
    change v76.rip+5 = _
    rw [pc76,BitVec.add_assoc];rfl
  have p81 := single81 (s:=v81) code pc81 h.live
  let v88 := op81 v81
  have pc88 : v88.rip = base+88 := by
    change v81.rip+7 = _
    rw [pc81,BitVec.add_assoc];rfl
  have p88 := single88 (s:=v88) code pc88 h.live
  let w := op88 v88
  have atCall : w.rip = base+95 := by
    change v88.rip+7 = _
    rw [pc88,BitVec.add_assoc];rfl
  have stack : w.regs.rsp = s.regs.rsp-88 := sp
  have push : w.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {w with regs := {w.regs with rsp := spillAddress s 12}, rip := installPC base, mem := w.mem.writeSize .q (spillAddress s 12) (base+100)}
  have call : step ⟨.call (.rel (28)),5⟩ w = out := by
    have link : w.rip+5#64 = base+100 := by rw [atCall,BitVec.add_assoc];rfl
    have target : w.rip+5#64+(28) = installPC base := by
      rw [link,installPC,BitVec.add_assoc];rfl
    exact exactCall w (28) _ _ _ h.live e.installValid target link push
  have edge := one (s:=w) (off:=95) code (by decide +kernel) atCall h.live dec95 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,p76.trans (p81.trans (p88.trans (edge))),
    pushStable (u:=out) (t:=t) (ret:=base+100) e rfl,⟨h.store (u:=out) e (base+100) rfl h.live h.df h.owner h.block,
    rfl,read_write_word w.mem (spillAddress s 12) (base+100),by decide⟩,rfl,?_⟩
  change Quic.InstallKeys.Args.mk t.regs.rbx 2 (t.regs.rbx+1832) (t.regs.rbx+1864)
    (Quic.InstallKeys.X86_64.childPC (installPC base)+4230) = _
  rw [poolPC,h.owner]
  rfl

def nextLog (base sp : Val) : List Event :=
  [⟨base+100,5,[(.write,sp-88-8,8)]⟩]

theorem nextPath (e : Entry base s) (r : Resumed base s t 100) :
    ∃ u, Path base t (nextLog base s.regs.rsp) u ∧
      Stable (bottom s) 1808 t.mem.read u.mem.read ∧ ReadyNext base s u := by
  obtain ⟨h,pc,sp⟩ := r
  have code := h.image e
  let w := t
  have atCall : w.rip = base+100 := pc
  have stack : w.regs.rsp = s.regs.rsp-88 := sp
  have push : w.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {w with regs := {w.regs with rsp := spillAddress s 12}, rip := nextPC base, mem := w.mem.writeSize .q (spillAddress s 12) (base+105)}
  have call : step ⟨.call (.rel (135)),5⟩ w = out := by
    have link : w.rip+5#64 = base+105 := by rw [atCall,BitVec.add_assoc];rfl
    have target : w.rip+5#64+(135) = nextPC base := by
      rw [link,nextPC,BitVec.add_assoc];rfl
    exact exactCall w (135) _ _ _ h.live e.nextValid target link push
  have edge := one (s:=w) (off:=100) code (by decide +kernel) atCall h.live dec100 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,edge,
    pushStable (u:=out) (t:=t) (ret:=base+105) e rfl,⟨h.store (u:=out) e (base+105) rfl h.live h.df h.owner h.block,
    rfl,read_write_word w.mem (spillAddress s 12) (base+105),by decide⟩,rfl,?_⟩
  change Quic.NextRxKeys.Args.mk t.regs.rbx _ _ (spillAddress s 12-136) = _
  rw [h.owner]
  rfl

end Quic.AppKeys.X86_64
