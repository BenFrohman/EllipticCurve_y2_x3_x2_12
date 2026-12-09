#!/usr/bin/env python3
"""Print Crossref metadata for the DOIs cited in refs.bib (network required)."""
import sys, json, urllib.request, re
dois = sys.argv[1:] or re.findall(r'doi\s*=\s*\{([^}]+)\}', open('refs.bib').read())
for d in dois:
    try:
        m = json.load(urllib.request.urlopen("https://api.crossref.org/works/" + d, timeout=30))['message']
        a = "; ".join((x.get('family','') + ', ' + x.get('given','')) for x in m.get('author', []))
        print(d, '|', m['title'][0], '|', a, '|', (m.get('container-title') or [''])[0], m.get('volume'), m.get('issue'),
              m.get('page') or m.get('article-number'), m['issued']['date-parts'][0][0])
    except Exception as e:
        print(d, 'ERR', e)
