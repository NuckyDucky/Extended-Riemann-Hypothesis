const buttons=[...document.querySelectorAll('[data-filter]')];
const cards=[...document.querySelectorAll('[data-category]')];
const count=document.querySelector('#lab-count');
function applyFilter(name) {
 let visible=0;
 for (const card of cards) {
   const show=name==='all'||card.dataset.category===name;
   card.hidden=!show;
   if(show)visible++;
 }
 for (const button of buttons) button.setAttribute('aria-pressed',String(button.dataset.filter===name));
 count.textContent='Showing '+visible+' instrument'+(visible===1?'':'s');
}
for (const button of buttons) button.addEventListener('click',()=>applyFilter(button.dataset.filter));
const urlFilter=new URL(location.href).searchParams.get('filter');
applyFilter(buttons.some(button=>button.dataset.filter===urlFilter)?urlFilter:'all');